"""Finite-sample geometry for residual-state clouds."""
from itertools import combinations
import numpy as np


def _rows(x):
    x = np.asarray(x, dtype=np.float64)
    if x.ndim != 2 or not np.isfinite(x).all() or min(x.shape) == 0:
        raise ValueError("expected a nonempty finite matrix of row vectors")
    return x


def distances(x):
    x = _rows(x)
    return np.linalg.norm(x[:, None, :] - x[None, :, :], axis=-1)


def distortion(before, after, relative_tolerance=1e-9):
    """Return sample kappa, pair count, and collapsed-pair count.

    Coincident input pairs are excluded. A collapsed noncoincident pair makes
    the finite-sample inverse Lipschitz constant infinite.
    """
    a, b = _rows(before), _rows(after)
    if a.shape != b.shape or len(a) < 2 or relative_tolerance < 0:
        raise ValueError("clouds must have matching shapes and at least two rows")
    i = np.triu_indices(len(a), 1)
    x, y = distances(a)[i], distances(b)[i]
    valid = x > relative_tolerance * max(float(np.median(x)), 1e-300)
    if not valid.any():
        raise ValueError("no distinct input pairs")
    collapsed = int(np.count_nonzero(valid & (y == 0)))
    ratios = y[valid] / x[valid]
    kappa = float('inf') if collapsed else float(ratios.max() / ratios.min())
    return {"kappa": kappa, "pairs": int(valid.sum()), "collapsed": collapsed}


def decompose_update(before, after):
    a, b = _rows(before), _rows(after)
    if a.shape != b.shape:
        raise ValueError("state shapes must match")
    n = np.linalg.norm(a, axis=-1, keepdims=True)
    if np.any(n == 0):
        raise ValueError("base states must be nonzero")
    u = a / n
    delta = b - a
    radial = (delta * u).sum(-1, keepdims=True) * u
    return radial, delta - radial


def layerwise_geometry(states):
    states = np.asarray(states, dtype=np.float64)
    if states.ndim != 3 or states.shape[1] < 2:
        raise ValueError("expected shape (samples, layers, features)")
    result = []
    for i in range(states.shape[1] - 1):
        a, b = states[:, i], states[:, i + 1]
        radial, tangent = decompose_update(a, b)
        total = float(np.sum(radial**2) + np.sum(tangent**2))
        entry = distortion(a, b)
        entry["radial_energy_fraction"] = float(np.sum(radial**2) / total) if total else 0.0
        result.append(entry)
    return result


def four_point(distance_matrix, tuples=None):
    """Return four-point delta, mean scale, and normalized Ptolemy excess.

    Excess is (d_ac*d_bd - d_ab*d_cd - d_ad*d_bc) / scale**2;
    the ordering matters and this is not spherical triangle angle excess.
    """
    d = np.asarray(distance_matrix, dtype=np.float64)
    if d.ndim != 2 or d.shape[0] != d.shape[1] or not np.isfinite(d).all() or np.any(d < 0):
        raise ValueError("expected a finite nonnegative square distance matrix")
    if not np.allclose(d, d.T) or not np.allclose(np.diag(d), 0):
        raise ValueError("distance matrix must be symmetric with zero diagonal")
    t = np.asarray(list(combinations(range(len(d)), 4)) if tuples is None else tuples, dtype=int)
    if t.ndim != 2 or t.shape[1] != 4 or len(t) == 0 or np.any(t < 0) or np.any(t >= len(d)) or any(len(set(row)) != 4 for row in t):
        raise ValueError("expected nonempty quadruples of distinct valid indices")
    a, b, c, e = t.T
    ab, ac, ae, bc, be, ce = d[a,b], d[a,c], d[a,e], d[b,c], d[b,e], d[c,e]
    sums = np.sort(np.stack((ab + ce, ac + be, ae + bc), axis=1), axis=1)
    scale = (ab + ac + ae + bc + be + ce) / 6
    if np.any(scale == 0):
        raise ValueError("degenerate quadruple")
    return {"delta": (sums[:, 2] - sums[:, 1]) / 2, "scale": scale,
            "normalized_delta": (sums[:, 2] - sums[:, 1]) / (2 * scale),
            "ptolemy_excess": (ac * be - ab * ce - ae * bc) / scale**2}


def curvature(states, tuples=None):
    x = _rows(states)
    n = np.linalg.norm(x, axis=1, keepdims=True)
    if np.any(n == 0):
        raise ValueError("spherical distances require nonzero states")
    u = x / n
    sphere = np.arccos(np.clip(u @ u.T, -1, 1))
    np.fill_diagonal(sphere, 0)
    return {"euclidean": four_point(distances(x), tuples), "spherical": four_point(sphere, tuples)}
