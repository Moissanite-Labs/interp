# SPDX-License-Identifier: MIT
"""Midpoint variational geodesics and Levi-Civita transport in small charts.

A metric callback takes points x[b, i] and returns G[b, i, j] together
with its first derivatives dG[b, k, i, j] = partial_k G_ij. Only the
Newton preconditioner needs second derivatives. The energy, its gradient
and the connection use the supplied first derivatives directly.
"""

import numpy as np
from scipy.linalg import solveh_banded


def _evaluate(metric, x):
    batch, d = x.shape
    g, dg = metric(x)
    if g.shape != (batch, d, d) or dg.shape != (batch, d, d, d):
        raise ValueError("invalid metric or derivative shape")
    if not (np.isfinite(g).all() and np.isfinite(dg).all() and
            np.allclose(g, g.swapaxes(1, 2), rtol=1e-12, atol=1e-14)):
        raise ValueError("expected a finite symmetric metric and finite derivatives")
    np.linalg.cholesky(g)
    return g, dg


def _path(points):
    x = np.asarray(points, dtype=float)
    if x.ndim != 2 or len(x) < 2 or x.shape[1] == 0 or not np.isfinite(x).all():
        raise ValueError("expected a finite path with at least two points")
    return x


def energy_gradient(metric, path):
    """Return sum of half squared edge speeds and the interior gradient."""
    x = _path(path)
    g, dg = _evaluate(metric, (x[1:] + x[:-1]) / 2)
    v = np.diff(x, axis=0)
    momentum = np.einsum("bij,bj->bi", g, v)
    # A midpoint moves half as far as either endpoint of its edge.
    shift = np.einsum("bkij,bi,bj->bk", dg, v, v) / 4
    grad = (momentum + shift)[:-1] + (shift - momentum)[1:]
    return float(np.sum(momentum * v) / 2), grad


def _hessian(metric, x):
    """Block tridiagonal path Hessian in LAPACK lower band storage."""
    m = (x[1:] + x[:-1]) / 2
    v = np.diff(x, axis=0)
    g, dg = _evaluate(metric, m)
    n, d = len(x) - 2, x.shape[1]
    # B_ij = partial_j (Gv)_i. C_ij = partial_ij (v^T G v) / 8.
    b = np.einsum("bjik,bk->bij", dg, v)
    c = np.empty_like(b)
    step = np.cbrt(np.finfo(float).eps)
    for j, h in enumerate(step * np.eye(d)):
        delta = metric(m + h)[1] - metric(m - h)[1]
        c[:, :, j] = np.einsum("bikl,bk,bl->bi", delta, v, v) / (16 * step)
    c = (c + c.swapaxes(1, 2)) / 2
    sym = (b + b.swapaxes(1, 2)) / 2
    diag = (g + sym + c)[:-1] + (g - sym + c)[1:]
    lower = (-g + b - sym + c)[1:-1]
    band = np.zeros((2 * d, n * d))
    for offset, blocks in enumerate((diag, lower)):
        k, i, j = np.indices(blocks.shape)
        row = offset * d + i - j
        use = row >= 0
        band[row[use], (k * d + j)[use]] = blocks[use]
    return band


def _newton_step(metric, x, grad):
    band = _hessian(metric, x)
    scale = np.max(np.abs(band[0]))
    for damping in (0, 1e-8, 1e-6, 1e-4, 1e-2, 0.1, 1, 10, 100):
        system = band.copy()
        system[0] += damping * scale
        try:
            return solveh_banded(system, -grad.ravel(), lower=True).reshape(grad.shape)
        except np.linalg.LinAlgError:
            continue
    raise ArithmeticError("could not regularize the path Hessian")


def relax(metric, path, *, tol=1e-13, iterations=60, direction=None):
    """Minimize energy with fixed endpoints and Armijo search.

    The default uses damped Newton. A direction(G, grad) callback such as
    Native.direction can supply a Gauss-Newton step using the edge metrics.
    """
    x = _path(path).copy()
    if len(x) == 2:
        return x
    for _ in range(iterations):
        energy, grad = energy_gradient(metric, x)
        if direction is None:
            step = _newton_step(metric, x, grad)
        else:
            step = direction(metric((x[1:] + x[:-1]) / 2)[0], grad)
        if np.max(np.abs(step)) <= tol:
            return x
        slope = float(np.sum(step * grad))
        for _ in range(30):
            trial = x.copy()
            trial[1:-1] += step
            try:
                value, _ = energy_gradient(metric, trial)
            except (ValueError, np.linalg.LinAlgError):
                value = np.inf
            if value <= energy + 1e-4 * slope + 8 * np.spacing(energy):
                x = trial
                break
            step *= 0.5
            slope *= 0.5
        else:
            raise ArithmeticError("geodesic line search failed")
    raise ArithmeticError("path failed to converge")


def christoffel(metric, x):
    """Levi-Civita coefficients Gamma^i_jk for a batch of points."""
    x = np.asarray(x, dtype=float)
    g, dg = _evaluate(metric, x)
    first = (dg.transpose(0, 2, 1, 3) + dg.transpose(0, 2, 3, 1) - dg) / 2
    return np.linalg.solve(g, first.reshape(*x.shape, -1)).reshape(first.shape)


def transport(metric, path):
    """Transport a basis by implicit midpoint integration along the edges."""
    x = _path(path)
    gamma = christoffel(metric, (x[1:] + x[:-1]) / 2)
    half = np.einsum("bijk,bj->bik", gamma, np.diff(x, axis=0)) / 2
    identity = np.eye(x.shape[1])
    result = identity
    for edge in np.linalg.solve(identity + half, identity - half):
        result = edge @ result
    return result


def refine(metric, start, end, *, edges=8, levels=5, direction=None):
    """Extrapolate the path and transport together at common grid points.

    Both midpoint schemes are symmetric. Each Richardson column eliminates
    the next even power of the mesh size on smooth geodesic branches.
    """
    if edges < 1 or levels < 1:
        raise ValueError("edges and levels must be positive")
    previous = []
    for level in range(levels):
        stride = 2**level
        initial = np.linspace(start, end, edges * stride + 1)
        path = relax(metric, initial, direction=direction)
        row = [np.vstack((path[::stride], transport(metric, path)))]
        for k, coarse in enumerate(previous, start=1):
            row.append(row[-1] + (row[-1] - coarse) / (4**k - 1))
        previous = row
    return previous[-1][:edges + 1], previous[-1][edges + 1:]


def softmax_pullback(weights, warp, ridge):
    """Small-chart Fisher metric given a warp returning values, Jacobians and Hessians.

    Warp arrays have shapes (batch, features), (batch, features, d) and
    (batch, features, d, d). This dense reference is for analytical tests.
    """
    weights = np.asarray(weights, dtype=float)

    def metric(x):
        values, jac, hess = warp(x)
        logits = values @ weights.T
        p = np.exp(logits - logits.max(axis=1, keepdims=True))
        p /= p.sum(axis=1, keepdims=True)
        score = np.einsum("vf,bfi->bvi", weights, jac)
        score -= np.sum(p[:, :, None] * score, axis=1, keepdims=True)
        weighted = p[:, :, None] * score
        g = np.einsum("bvi,bvj->bij", weighted, score) + ridge * np.eye(x.shape[1])
        # Differentiating p gives the third central moment. The remaining
        # terms differentiate each score. Its centering drops out in expectation.
        third = np.einsum("bvk,bvi,bvj->bkij", weighted, score, score)
        mixed = np.einsum("vf,bfki,bvj->bkij", weights, hess, weighted)
        return g, third + mixed + mixed.swapaxes(2, 3)

    return metric
