# SPDX-License-Identifier: MIT
"""Finite-panel projection, echo, and subspace intervention operators."""

import numpy as np


def _labels(x, n=None):
    x = np.asarray(x)
    if x.ndim != 1 or not x.size or (n is not None and x.size != n):
        raise ValueError("labels must be nonempty vectors with matching row counts")
    if x.dtype.kind not in 'biufUS' or (x.dtype.kind in 'f' and not np.isfinite(x).all()):
        raise ValueError("labels must be finite numbers or strings")
    return x


def _matrix(x):
    x = np.asarray(x, dtype=float)
    if x.ndim != 2 or not all(x.shape) or not np.isfinite(x).all():
        raise ValueError("expected a nonempty finite matrix")
    return x


def _onehot(ids):
    _, inv = np.unique(ids, return_inverse=True)
    return np.eye(inv.max() + 1)[inv]


def _projector(x):
    u, s, _ = np.linalg.svd(x, full_matrices=False)
    rank = np.count_nonzero(s > np.finfo(float).eps * max(x.shape) * s[0]) if s.size and s[0] else 0
    q = u[:, :rank]
    return q @ q.T


def nested_operand_additive_projector(a_ids, b_ids):
    """Project rows onto the centered, full one-hot additive operand span.

    The intercept is removed: use centered data with this projector. Labels
    may be arbitrary numeric or string category IDs, including unbalanced panels.
    """
    a = _labels(a_ids)
    b = _labels(b_ids, len(a))
    x = np.column_stack((_onehot(a), _onehot(b)))
    return _projector(x - x.mean(axis=0))


def nonlinear_unique_sum_fraction(H, a_ids, b_ids, k_ids):
    """Extra joint sum-group sum of squares / total centered sum of squares.

    The joint design contains both complete operand one-hot sets and k one-hot
    indicators. The denominator is total centered H energy, not residual energy.
    Constant H has an undefined fraction and raises ValueError.
    """
    h = _matrix(H)
    a, b, k = (_labels(x, len(h)) for x in (a_ids, b_ids, k_ids))
    add = nested_operand_additive_projector(a, b)
    x = np.column_stack((_onehot(a), _onehot(b), _onehot(k)))
    joint = _projector(x - x.mean(axis=0))
    centered = h - h.mean(axis=0)
    den = np.sum(centered * centered)
    if den == 0:
        raise ValueError("fraction is undefined for constant H")
    residual = (joint - add) @ centered
    return float(np.sum(residual * residual) / den)


def nested_prefix_echo_null(E_a, E_b, k_ids):
    """Return sorted k labels and group centroids of concatenated operand rows.

    E_a and E_b are per-example embedding rows; no contextual model is used.
    """
    a, b = _matrix(E_a), _matrix(E_b)
    if len(a) != len(b):
        raise ValueError("operand row counts must match")
    k = _labels(k_ids, len(a))
    labels, inv = np.unique(k, return_inverse=True)
    x = np.concatenate((a, b), axis=1)
    return labels, np.stack([x[inv == i].mean(axis=0) for i in range(len(labels))])


def centroid_span_basis(residuals, labels):
    """Orthonormal columns spanning centered class centroids of residuals."""
    x = _matrix(residuals)
    labels = _labels(labels, len(x))
    _, inv = np.unique(labels, return_inverse=True)
    centroids = np.stack([x[inv == i].mean(axis=0) for i in range(inv.max() + 1)])
    centroids -= centroids.mean(axis=0)
    _, s, vt = np.linalg.svd(centroids, full_matrices=False)
    rank = np.count_nonzero(s > np.finfo(float).eps * max(centroids.shape) * s[0]) if s.size and s[0] else 0
    return vt[:rank].T


def ablate_and_rescue_subspace(H, Q_span, donor_vec):
    """Return (ablation, rescue): remove H's span component, add donor's.

    H may be a vector or a row matrix; donor may be one vector or matching H.
    Q_span contains orthonormal columns. No centering is applied to the edit.
    """
    h, q, donor = (np.asarray(x, dtype=float) for x in (H, Q_span, donor_vec))
    if h.ndim not in (1, 2) or not h.size or q.ndim != 2 or q.shape[0] != h.shape[-1] or donor.shape not in ((h.shape[-1],), h.shape) or not all(np.isfinite(x).all() for x in (h, q, donor)):
        raise ValueError("incompatible finite H, basis, or donor")
    if not np.allclose(q.T @ q, np.eye(q.shape[1]), rtol=1e-10, atol=1e-10):
        raise ValueError("basis columns must be orthonormal")
    ablated = h - (h @ q) @ q.T
    return ablated, ablated + (donor @ q) @ q.T


def matched_orthogonal_control(vec, rng):
    """Draw a Gaussian direction orthogonal to vec with the same Euclidean norm."""
    v = np.asarray(vec, dtype=float)
    if v.ndim != 1 or not v.size or not np.isfinite(v).all():
        raise ValueError("vec must be a nonempty finite vector")
    norm = np.linalg.norm(v)
    if norm == 0:
        return np.zeros_like(v)
    if v.size < 2:
        raise ValueError("no nonzero orthogonal direction in one dimension")
    unit = v / norm
    z = np.asarray(rng.normal(size=v.shape), dtype=float)
    z -= (z @ unit) * unit
    zn = np.linalg.norm(z)
    if not np.isfinite(zn) or zn <= np.finfo(float).eps * v.size:
        raise ValueError("random draw has no usable orthogonal component")
    return z * (norm / zn)
