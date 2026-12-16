# SPDX-License-Identifier: MIT
"""Finite spectral version of the cloud tail, two chains and geodesic.

Arrays are SPD matrices with arbitrary leading batch axes. Heights are log
radii, so total volume is half the log determinant. We use the Euclidean
norm of the heights, sqrt(d) times their probability-law RMS. The two-chain
join and meet below are pairwise spectral envelopes. Arbitrary SPD matrices
do not form a lattice in the Loewner order.
"""
import ctypes as ct
from pathlib import Path
import subprocess
import tempfile

import numpy as np

from native import FLAGS


def _matrix(x):
    x = np.asarray(x, dtype=float)
    if (x.ndim < 2 or x.shape[-1] != x.shape[-2] or not x.size
            or not np.isfinite(x).all()
            or not np.allclose(x, x.swapaxes(-1, -2), rtol=1e-12, atol=1e-14)):
        raise ValueError("expected nonempty finite symmetric matrices")
    return x


def _parameter(x, segment=False):
    x = np.asarray(x, dtype=float)
    if not x.size or not np.isfinite(x).all() or (segment and np.any((x < 0) | (x > 1))):
        raise ValueError("expected finite parameter, in [0, 1] for interpolation")
    return x


def _pair(a, c):
    a, c = _matrix(a), _matrix(c)
    if a.shape[-1] != c.shape[-1]:
        raise ValueError("clouds must use the same dimension")
    return np.broadcast_arrays(a, c)


def _factor(a):
    try:
        return np.linalg.cholesky(a)
    except np.linalg.LinAlgError as e:
        raise ValueError("expected positive definite matrices") from e


def _spectrum(a, c):
    # Relative radii are singular values of L_a^-1 L_c. Forming the
    # relative covariance first would square the condition number.
    lower = _factor(a)
    # Equilibrate rows only when coordinate scales span over four decades.
    radii_a = np.sqrt(a.diagonal(axis1=-2, axis2=-1))
    wide = radii_a.max(axis=-1) > 1e4 * radii_a.min(axis=-1)
    scale = np.where(wide[..., None], radii_a, 1)[..., None]
    left, radii, _ = np.linalg.svd(np.linalg.solve(lower / scale, _factor(c) / scale))
    if not np.all(np.isfinite(radii) & (radii > 0)):
        raise ValueError("unresolved relative spectrum")
    return lower @ left, np.log(radii)


def _lift(basis, xi):
    factor = basis * np.exp(xi)[..., None, :]
    return factor @ factor.swapaxes(-1, -2)


def volume(a):
    """Total log volume. Divide by the register dimension to obtain v."""
    return np.log(_factor(_matrix(a)).diagonal(axis1=-1, axis2=-2)).sum(axis=-1)


def heights(a, c):
    """Relative log radii of C in A, descending."""
    return _spectrum(*_pair(a, c))[1]


def tail(a, c, s=0.):
    """Normalized volume supplied by C shifted by -s over A."""
    return np.maximum(heights(a, c) - _parameter(s)[..., None], 0).mean(axis=-1)


def gap(c, a):
    """Directed excess supplied by C over A, in total log volume."""
    return np.maximum(heights(a, c), 0).sum(axis=-1)


def distance(a, c):
    return np.linalg.norm(heights(a, c), axis=-1)


def join_meet(a, c):
    basis, xi = _spectrum(*_pair(a, c))
    return _lift(basis, np.maximum(xi, 0)), _lift(basis, np.minimum(xi, 0))


def geodesic(a, c, u):
    """Constant-speed segment. Broadcast u against the matrix batch axes."""
    a, c = _pair(a, c)
    u = _parameter(u, segment=True)
    basis, xi = _spectrum(a, c)
    result = _lift(basis, xi * u[..., None])
    t = u[..., None, None]
    return np.where(t == 0, a, np.where(t == 1, c, result))


class NativeCloud:
    """Batched C11 kernels. Build once, with only the C math library."""

    def __init__(self):
        source = Path(__file__).resolve().with_name("csrc") / "cloud_cat0.c"
        with tempfile.TemporaryDirectory() as tmp:
            lib = Path(tmp) / "cloud_cat0.so"
            subprocess.run(["cc", *FLAGS, "-fPIC", "-shared", str(source), "-lm", "-o", str(lib)],
                           check=True)
            self.lib = ct.CDLL(str(lib))
        array = np.ctypeslib.ndpointer(np.float64, flags=("C_CONTIGUOUS", "ALIGNED"))
        for fn in (self.lib.cloud_geodesic, self.lib.cloud_metrics):
            fn.argtypes = [ct.c_size_t, ct.c_size_t, array, array, array, array]
            fn.restype = ct.c_int
        self.lib.cloud_join_meet.argtypes = [ct.c_size_t, ct.c_size_t, array, array, array]
        self.lib.cloud_join_meet.restype = ct.c_int

    def _call(self, a, c, param, segment):
        a, c = _pair(a, c)
        t = _parameter(param, segment)
        d = a.shape[-1]
        shape = np.broadcast_shapes(a.shape[:-2], t.shape)
        x, y, z = (np.require(np.broadcast_to(arg, dims), requirements=["C", "A"])
                   for arg, dims in [(a, (*shape, d, d)), (c, (*shape, d, d)), (t, shape)])
        out = np.empty((*shape, d, d) if segment else (*shape, 3))
        fn = self.lib.cloud_geodesic if segment else self.lib.cloud_metrics
        if fn(z.size, d, x, y, z, out):
            raise ValueError("expected resolvable SPD clouds of dimension 1 to 32")
        return out

    def geodesic(self, a, c, u):
        return self._call(a, c, u, True)

    def join_meet(self, a, c):
        """Return both spectral envelopes from a shared decomposition."""
        x, y = (np.require(t, requirements=["C", "A"]) for t in _pair(a, c))
        d = x.shape[-1]
        out = np.empty((*x.shape[:-2], 2, d, d))
        if self.lib.cloud_join_meet(x.size // (d*d), d, x, y, out):
            raise ValueError("expected resolvable SPD clouds of dimension 1 to 32")
        return out[..., 0, :, :], out[..., 1, :, :]

    def metrics(self, a, c, s=0.):
        """Return F_AC(s), Delta(C,A) and d(A,C). Only F uses the shift."""
        values = self._call(a, c, s, False)
        return values[..., 0], values[..., 1], values[..., 2]
