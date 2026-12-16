# SPDX-License-Identifier: MIT
"""Projected Fisher geometry of a fixed-prefix next-token distribution."""
import numpy as np

from decoder import softmax


def unit(x):
    norm = np.linalg.norm(x, axis=-1, keepdims=True)
    if np.any(norm < 1e-12):
        raise ValueError("Zero direction")
    return x / norm


def frame(vectors):
    """Batched row Gram-Schmidt. Preserve the sign of the leading contrast."""
    rows = []
    for v in vectors:
        for u in rows:
            v = v - (v * u).sum(axis=-1, keepdims=True) * u
        rows.append(unit(v))
    return np.stack(rows, axis=1)


def fisher(logits, rank, ridge, curvature=False):
    """Return g and optionally <F_ij,F_k> and Gaussian curvature for a 2D chart.

    F = (2 sqrt(p), sqrt(ridge) x). No vocabulary-by-residual Jacobian.
    Order of second derivatives in logits is 00, 01, 11.
    """
    p = softmax(logits[:, :1].astype(float))
    score = logits[:, 1:rank + 1].astype(float)
    score -= (p * score).sum(axis=-1, keepdims=True)
    jac = score * np.sqrt(p)
    g = jac @ jac.transpose(0, 2, 1)
    result = g + ridge * np.eye(rank)
    if logits.shape[1] == 1 + rank:
        return result
    if rank != 2 or logits.shape[1] != 6:
        raise ValueError("Mixed derivatives require a two-dimensional chart")
    hess = logits[:, 3:].astype(float)
    hess -= (p * hess).sum(axis=-1, keepdims=True)
    for k, (i, j) in enumerate(((0, 0), (0, 1), (1, 1))):
        hess[:, k] += 0.5 * score[:, i] * score[:, j] - g[:, i, j, None]
    hess *= np.sqrt(p)
    lower = hess @ jac.transpose(0, 2, 1)
    first_kind = lower[:, [[0, 1], [1, 2]]]
    if not curvature:
        return result, first_kind
    # Gauss equation in the Euclidean square-root embedding, including the ridge.
    normal = hess @ hess.transpose(0, 2, 1) - lower @ np.linalg.solve(result, lower.transpose(0, 2, 1))
    return result, first_kind, (normal[:, 0, 2] - normal[:, 1, 1]) / np.linalg.det(result)


class Chart:
    """One affine slice per prompt. All coordinates use the same relative ridge."""

    def __init__(self, model, ctx, layer, axes, ridge=1.0):
        self.model, self.ctx, self.layer = model, ctx, layer
        self.origin = ctx.states[layer][:len(axes)].astype(float)
        self.scale = np.linalg.norm(self.origin, axis=-1)
        self.basis = axes * self.scale[:, None, None]
        self.ridge = ridge

    def embed(self, rows, x):
        return self.origin[rows] + np.einsum("bi,bid->bd", x, self.basis[rows])

    def evaluate(self, rows, x, derivatives=0, readout=None):
        return self.model.suffix(self.ctx, self.layer, rows, self.embed(rows, x),
                                 self.basis[rows] if derivatives else None, derivatives == 2, readout)

    def geometry(self, x, curvature=False):
        """Evaluate a batch of paths in small chunks, retaining only metric blocks."""
        n, m, d = x.shape
        rows, points = np.repeat(np.arange(n), m), x.reshape(-1, d)
        blocks = []
        for i in range(0, len(rows), 24):
            sl = slice(i, i + 24)
            z = self.evaluate(rows[sl], points[sl], 2)
            blocks.append(fisher(z, d, self.ridge, curvature))
        return tuple(np.concatenate(seq).reshape(n, m, *seq[0].shape[1:]) for seq in zip(*blocks))


def action(chart, path, penalty=None):
    """Discrete midpoint energy, length and exact variation in the active plane."""
    delta = np.diff(path, axis=1)
    g, lower = chart.geometry((path[:, 1:] + path[:, :-1]) * 0.5)
    flux = np.einsum("bmij,bmj->bmi", g, delta)
    squared = (flux * delta).sum(axis=2)
    # A midpoint moves half as far as either endpoint.
    half = 0.5 * np.einsum("bmijk,bmj,bmk->bmi", lower, delta, delta)
    energy = 0.5 * squared.sum(axis=1)
    if penalty is not None:
        # A scalar function of each midpoint contributes equally to its endpoints.
        extra, derivative = penalty(g, lower)
        energy += extra.sum(axis=1)
        half += 0.5 * derivative
    grad = flux[:, :-1] - flux[:, 1:] + half[:, :-1] + half[:, 1:]
    return energy, np.sqrt(squared).sum(axis=1), g, grad


def relax(chart, native, lerp, slerp, iterations=9, *, penalty=None):
    """Batched line search with separate acceptance and damping for every prompt."""
    left, sphere = action(chart, lerp, penalty), action(chart, slerp, penalty)
    use = sphere[0] < left[0]
    x = np.where(use[:, None, None], slerp, lerp)
    state = [np.where(use.reshape((-1,) + (1,) * (a.ndim - 1)), b, a) for a, b in zip(left, sphere)]
    step = np.ones((len(x), 1, 1))
    accepted = np.zeros(len(x), dtype=int)
    for _ in range(iterations):
        energy, _, g, grad = state
        damping = 0.04 * np.trace(g, axis1=2, axis2=3).mean(axis=1)
        direction = np.stack([native.direction(a + d * np.eye(2), b) for a, b, d in zip(g, grad, damping)])
        bound = np.linalg.norm(np.diff(x, axis=1), axis=2).mean(axis=1)
        peak = np.linalg.norm(direction, axis=2).max(axis=1)
        step = np.minimum(step, (bound / np.maximum(peak, 1e-15))[:, None, None])
        trial = x.copy()
        trial[:, 1:-1] += step * direction
        new = action(chart, trial, penalty)
        ok = new[0] < energy
        x[ok] = trial[ok]
        for a, b in zip(state, new):
            a[ok] = b[ok]
        accepted += ok
        step *= np.where(ok, 1.5, 0.35)[:, None, None]
    return {"lerp": (lerp, *left[:2]), "slerp": (slerp, *sphere[:2]), "geo": (x, *state[:2])}, accepted


def connection(g, lower):
    """SO(2) spin connection in the Gram-Schmidt frame starting along axis 0."""
    proj = g[..., 0, 1] / g[..., 0, 0]
    return (lower[..., :, 0, 1] - proj[..., None] * lower[..., :, 0, 0]) / np.sqrt(np.linalg.det(g))[..., None]


def loops(chart, side=0.01):
    """Counterclockwise square, Simpson edge integration and a half-scale control."""
    corners = np.array([[-1., -1.], [1., -1.], [1., 1.], [-1., 1.]]) * side / 2
    edges = np.roll(corners, -1, axis=0) - corners
    points = np.concatenate((corners, corners + edges / 2))
    grid = np.vstack((np.zeros((1, 2)), points, points / 2))
    g, lower, k = chart.geometry(np.broadcast_to(grid, (len(chart.origin), *grid.shape)), curvature=True)
    omega = connection(g, lower)

    def integral(start, size):
        vertex, mid = omega[:, start:start + 4], omega[:, start + 4:start + 8]
        mean = (vertex + 4 * mid + np.roll(vertex, -1, axis=1)) / 6
        return -np.einsum("bki,ki->b", mean, edges * size)

    angle, half = integral(1, 1.0), integral(9, 0.5)
    area = side**2 * np.sqrt(np.linalg.det(g[:, 0]))
    return dict(K=k[:, 0], angle=angle, half_angle=half, defect=2 * abs(np.sin(angle / 2)),
                area=area, half_density=4 * half / area)
