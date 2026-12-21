# SPDX-License-Identifier: MIT
"""Deterministic geometry, alignment and graph templates for item clouds."""

import numpy as np


def _matrix(x):
    x = np.asarray(x, dtype=float)
    if x.ndim != 2 or min(x.shape) == 0 or not np.isfinite(x).all():
        raise ValueError("expected a nonempty finite matrix")
    return x


def pillar_split(x, k):
    """Return top-k uncentered SVD reconstruction and its semantic tail."""
    x = _matrix(x)
    if not isinstance(k, (int, np.integer)) or not 0 <= k <= min(x.shape):
        raise ValueError("k must be an integer in [0, min(shape)]")
    u, s, vt = np.linalg.svd(x, full_matrices=False)
    pillars = (u[:, :k] * s[:k]) @ vt[:k]
    return pillars, x-pillars


def _center(x):
    x = _matrix(x)
    return x - x.mean(axis=0, keepdims=True)


def linear_cka(a, b):
    a, b = _center(a), _center(b)
    if a.shape[0] != b.shape[0]:
        raise ValueError("item counts must match")
    aa, bb = a.T @ a, b.T @ b
    den = np.linalg.norm(aa) * np.linalg.norm(bb)
    if den == 0:
        raise ValueError("CKA is undefined for a constant cloud")
    return float(np.linalg.norm(a.T @ b)**2 / den)


def mutual_knn(a, b, k):
    """Mean per-item overlap of the two k-neighbor sets, excluding self.

    Cosine-similarity ties break by item index; zero rows are rejected. This is the cross-cloud mKNN@k used
    in the underlying study, rather than mutual edges within one cloud.
    """
    a, b = _matrix(a), _matrix(b)
    n = a.shape[0]
    if b.shape[0] != n or not isinstance(k, (int, np.integer)) or not 0 < k < n:
        raise ValueError("matching item counts and 0 < k < n required")
    def neighbors(x):
        norms = np.linalg.norm(x, axis=1)
        if np.any(norms == 0):
            raise ValueError("cosine neighbors are undefined for zero rows")
        unit = x / norms[:, None]
        sim = unit @ unit.T
        np.fill_diagonal(sim, -np.inf)
        return np.argsort(-sim, axis=1, kind="stable")[:, :k]
    na, nb = neighbors(a), neighbors(b)
    return float(np.mean([len(set(x) & set(y))/k for x, y in zip(na, nb)]))


def procrustes_r2(a, b):
    """Centered Frobenius-normalized fit; zero-pad features if widths differ."""
    a, b = _center(a), _center(b)
    if a.shape[0] != b.shape[0]:
        raise ValueError("item counts must match")
    na, nb = np.linalg.norm(a), np.linalg.norm(b)
    if na == 0 or nb == 0:
        raise ValueError("Procrustes fit is undefined for a constant cloud")
    return float(2 * np.linalg.svd((a/na).T @ (b/nb), compute_uv=False).sum() - 1)


def rank1_upper_bound(cloud):
    """Upper bound on fit to any rank-one cloud, after centering."""
    x = _center(cloud)
    s = np.linalg.svd(x, compute_uv=False)
    norm = np.linalg.norm(s)
    if norm == 0:
        raise ValueError("constant cloud has no variance fraction")
    return float(2*s[0]/norm - 1)


def graph_template(n, kind):
    """Return centered Frobenius-normalized P3, C2, or C3 and eigenvalues."""
    if not isinstance(n, (int, np.integer)) or n < 5 or kind not in ("P3", "C2", "C3"):
        raise ValueError("n must be at least 5 and kind P3, C2 or C3")
    k = np.arange(n)
    if kind == "P3":
        freq = np.arange(1, 4)
        basis = np.cos(np.pi*(k[:, None]+0.5)*freq/n)
        eigenvalues = 2-2*np.cos(np.pi*freq/n)
    else:
        t = 2*np.pi*k/n
        basis = np.column_stack((np.cos(t), np.sin(t), np.cos(2*t)))[:, :2 if kind == "C2" else 3]
        eigenvalues = (2-2*np.cos(2*np.pi*np.array([1, 1, 2])/n))[:basis.shape[1]]
    basis -= basis.mean(axis=0)
    basis /= np.linalg.norm(basis)
    return basis, eigenvalues


def eigen_residual(basis, eigenvalues, cycle=False):
    basis = _matrix(basis)
    eigenvalues = np.asarray(eigenvalues, dtype=float)
    n = basis.shape[0]
    if n < 3 or eigenvalues.shape != (basis.shape[1],) or not np.isfinite(eigenvalues).all():
        raise ValueError("invalid eigenvalues or graph size")
    edges = np.diff(np.eye(n), axis=0)
    if cycle:
        edges = np.vstack((edges, np.eye(n)[0]-np.eye(n)[-1]))
    return float(np.max(np.abs(edges.T @ edges @ basis - basis*eigenvalues)))


def wrap_ratio(cloud):
    x = _matrix(cloud)
    if len(x) < 3:
        raise ValueError("at least three items required")
    den = np.linalg.norm(x[0]-x[len(x)//2])
    if den == 0:
        raise ValueError("wrap ratio denominator is zero")
    return float(np.linalg.norm(x[0]-x[-1])/den)


def permutation_pvalue(observed, null, tolerance=1e-12):
    """Upper-tail plus-one Monte Carlo p-value, counting ties within tolerance."""
    null = np.asarray(null, dtype=float)
    if null.ndim != 1 or null.size == 0 or not np.isfinite(null).all() or not np.isfinite(observed) or not np.isfinite(tolerance) or tolerance < 0:
        raise ValueError("finite observed and nonempty null; nonnegative tolerance required")
    return float((1 + np.count_nonzero(null >= observed-tolerance))/(null.size+1))
