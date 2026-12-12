# SPDX-License-Identifier: MIT
"""Univariate multiplicity codes for probes with packet-level faults.

Each row contains Hasse coefficients [f, f', f''/2] or just [f] for
Reed-Solomon. Coefficients are always in ascending monomial order. These
are tests on a scalar polynomial, inspired by the packet functionals of
the ABC preprint. Its tensor decoder has different hypotheses.
"""
import ctypes as ct
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
import subprocess
import tempfile

import numpy as np

from native import FLAGS


class DecodeError(ValueError):
    """No unique polynomial recovered within the requested error budget."""


def radius(m, degree, multiplicity=3):
    """Number of arbitrary whole-packet faults correctable in the worst case."""
    return (multiplicity * m - degree - 1) // (2 * multiplicity)


def _validate(x, y, degree, errors):
    if (x.ndim != 1 or y.ndim != 2 or len(x) != len(y) or y.shape[1] not in (1, 3)
            or len(set(x)) != len(x)):
        raise ValueError("expected distinct nodes and one or three coefficients per node")
    if not all(isinstance(i, (int, np.integer)) and i >= 0 for i in (degree, errors)):
        raise ValueError("expected a nonnegative degree and error budget")
    if y.shape[1] * (len(x) - errors) <= degree:
        raise DecodeError("insufficient clean equations")


def _design(x, degree, s):
    """Common monomial tests, shape (node, Hasse order, monomial)."""
    a = np.zeros((len(x), s, degree + 1), dtype=x.dtype)
    for r in range(s):
        for j in range(r, degree + 1):
            a[:, r, j] = comb(j, r) * x**(j - r)
    return a


@cache
def _native():
    source = Path(__file__).resolve().with_name("csrc") / "ksy_packets.c"
    with tempfile.TemporaryDirectory() as tmp:
        library = Path(tmp) / "ksy_packets.so"
        subprocess.run(["cc", *FLAGS, "-shared", "-fPIC", str(source), "-lm", "-o", str(library)],
                       check=True)
        fn = ct.CDLL(str(library)).ksy_consensus
    array = np.ctypeslib.ndpointer(np.float64, flags=("C_CONTIGUOUS", "ALIGNED"))
    fn.argtypes = [ct.c_size_t] * 3 + [array] * 3
    fn.restype = ct.c_int
    return fn


def _scaled(nodes, packets, degree, errors):
    x, y = np.asarray(nodes, float), np.asarray(packets, float)
    _validate(x, y, degree, errors)
    if not np.isfinite(x).all() or not np.isfinite(y).all():
        raise ValueError("expected finite nodes and jets")
    scale = np.max(abs(x)) or 1.
    return x / scale, y * scale**np.arange(y.shape[1]), scale**np.arange(degree + 1)


def scores(nodes, packets, coef):
    """Residual norm per packet in the same units as fit()."""
    x, y, powers = _scaled(nodes, packets, len(coef)-1, 0)
    return np.linalg.norm(_design(x, len(coef)-1, y.shape[1]) @ (coef * powers) - y, axis=1)


def _regress(a, y, huber=False):
    a = a.reshape(-1, a.shape[-1])
    y = y.ravel()
    coef = np.linalg.lstsq(a, y, rcond=None)[0]
    if huber:
        for _ in range(100):
            err = abs(a @ coef - y)
            # Huber IRLS with a residual-based scale and a roundoff floor.
            cutoff = max(1.345 * np.median(err) / 0.67449, 1e-11)
            w = np.sqrt(cutoff / np.maximum(err, cutoff))
            new = np.linalg.lstsq(a * w[:, None], y * w, rcond=None)[0]
            if np.max(abs(new - coef)) < 1e-12:
                return new
            coef = new
    return coef


def fit(nodes, packets, degree, errors=0, method="consensus"):
    """Fit FP64 packets, rescaling derivative units to the probe interval.

    'consensus' uses C11 least trimmed squares over all m-errors subsets
    (up to 16 nodes and degree 16). Use 'wb' for a polynomial with gross
    faults, 'l2' or 'huber' for regression on every row.
    """
    x, y, powers = _scaled(nodes, packets, degree, errors)
    if method == "consensus":
        if len(x) > 16 or degree > 16 or y.shape[1] != 3:
            raise ValueError("consensus needs triples, at most 16 nodes and degree at most 16")
        coef = np.empty(degree + 1)
        if _native()(len(x), degree, errors, x, np.ascontiguousarray(y), coef):
            raise DecodeError("no stable packet subset")
    elif method == "wb":
        coef = _welch_berlekamp(x, y, degree, errors)
    elif method in ("l2", "huber"):
        coef = _regress(_design(x, degree, y.shape[1]), y, method == "huber")
    else:
        raise ValueError(f"unknown fitting method {method}")
    return coef / powers


def _solve_exact(a, b):
    """Eliminate over Q. A nonminimal locator can leave free coefficients."""
    table = np.column_stack((a, b))
    pivots = []
    for j in range(a.shape[1]):
        i = len(pivots)
        k = next((k for k in range(i, len(table)) if table[k, j]), None)
        if k is None:
            continue
        table[[k, i]] = table[[i, k]]
        table[i, j:] *= Fraction(1) / table[i, j]
        for k in range(i+1, len(table)):
            if table[k, j]:
                table[k, j:] -= table[k, j] * table[i, j:]
        pivots.append(j)
    if any(table[len(pivots):, -1]):
        raise DecodeError("inconsistent packet equations")
    result = np.full(a.shape[1], Fraction(0), dtype=object)
    for i, j in reversed(list(enumerate(pivots))):
        result[j] = table[i, -1] - table[i, j+1:-1] @ result[j+1:]
    return result


def _welch_berlekamp(x, y, degree, errors):
    """Solve Q = y E modulo (t-x_i)^s at each node, E monic of degree s e."""
    m, s = y.shape
    if errors > radius(m, degree, s):
        raise DecodeError("outside the unique Welch-Berlekamp radius")
    d = s * errors
    q = _design(x, degree + d, s)
    prod = np.zeros_like(q[:, :, :d+1])
    for r in range(s):
        prod[:, r:] += y[:, r, None, None] * q[:, :s-r, :d+1]
    a = np.concatenate([q, -prod[:, :, :-1]], axis=2).reshape(m*s, -1)
    b = prod[:, :, -1].ravel()
    exact = x.dtype == object
    sol = _solve_exact(a, b) if exact else np.linalg.lstsq(a, b, rcond=None)[0]
    numerator = sol[:degree+d+1]
    locator = np.append(sol[degree+d+1:], 1)
    coef = np.empty(degree+1, dtype=x.dtype)
    for i in range(degree, -1, -1):
        coef[i] = numerator[d+i]
        numerator[i:i+d+1] -= coef[i] * locator
    tests = q[:, :, :degree+1]
    residual = tests @ coef - y
    if exact:
        if any(numerator) or np.count_nonzero(residual.any(axis=1)) > errors:
            raise DecodeError("failed quotient or packet check")
    else:
        # Polynomial division by a clustered locator can lose precision.
        # Refit on its apparent inliers, then verify enough whole packets.
        retain = np.argsort(np.linalg.norm(residual, axis=1))[:m-errors]
        coef = _regress(tests[retain], y[retain])
        good = np.isclose(tests @ coef, y, atol=1e-8, rtol=1e-8).all(axis=1)
        if good.sum() < m-errors:
            raise DecodeError("inconsistent numerical packets")
    return coef


def _unique_candidate(x, y, degree, errors):
    """Beyond half distance, accept only a singleton list on tiny grids."""
    m, s = y.shape
    if m > 16:
        raise ValueError("list search limited to 16 nodes")
    tests = _design(x, degree, s)
    width = degree + 1
    needed = (degree + s) // s
    # Among the first errors + needed nodes, at least needed must agree.
    candidate = None
    for subset in combinations(range(errors + needed), needed):
        rows = list(subset)
        coef = _solve_exact(tests[rows].reshape(-1, width)[:width], y[rows].ravel()[:width])
        if np.count_nonzero((tests @ coef != y).any(axis=1)) <= errors:
            if candidate is not None and (candidate != coef).any():
                raise DecodeError("ambiguous packets")
            candidate = coef
    if candidate is None:
        raise DecodeError("no matching polynomial")
    return candidate


def decode_exact(nodes, packets, degree, errors=0):
    """Recover coefficients over Q or raise DecodeError on failure or ambiguity.

    Use Welch-Berlekamp through the unique radius. Outside it, exhaustively
    identify singleton lists. No adversarial guarantee applies there.
    """
    def rational(v):
        # Never let a fixed-width NumPy integer into Fraction arithmetic.
        return Fraction(v.item() if isinstance(v, np.generic) else v)

    convert = np.vectorize(rational, otypes=[object])
    x, y = convert(nodes), convert(packets)
    _validate(x, y, degree, errors)
    if errors <= radius(len(x), degree, y.shape[1]):
        return _welch_berlekamp(x, y, degree, errors)
    return _unique_candidate(x, y, degree, errors)
