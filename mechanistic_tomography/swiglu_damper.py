# SPDX-License-Identifier: MIT
"""Reactive residual interventions and the exact SwiGLU directional derivative."""

import numpy as np


def reactive_response(x, a, f, control_direction):
    """Evaluate f at x and x+a; match the deleted norm orthogonal to x and a.

    The supplied control direction must have a nonzero component outside span(x,a)
    whenever the deleted component is nonzero. All inputs are single vectors.
    """
    x, a, z = (np.asarray(v, dtype=float) for v in (x, a, control_direction))
    if x.ndim != 1 or x.shape != a.shape or x.shape != z.shape or not all(np.isfinite(v).all() for v in (x, a, z)):
        raise ValueError("x, a and control_direction must be finite vectors of equal shape")
    aa = float(a @ a)
    if aa == 0:
        raise ValueError("attention direction must be nonzero")
    y = x + a
    b, m = (np.asarray(f(v), dtype=float) for v in (x, y))
    if b.shape != x.shape or m.shape != x.shape or not np.isfinite(b).all() or not np.isfinite(m).all():
        raise ValueError("f must return finite vectors matching x")
    r = m - b
    gain = float(r @ a / aa)
    q = min(0.0, gain) * a
    h = y + m
    norm_q = np.linalg.norm(q)
    control = np.zeros_like(a)
    if norm_q:
        # SVD handles collinear x and a without dividing by a vanishing residual.
        u, s, _ = np.linalg.svd(np.column_stack((a, x)), full_matrices=False)
        rank = np.count_nonzero(s > np.finfo(float).eps * max(x.size, 2) * s[0])
        z = z - u[:, :rank] @ (u[:, :rank].T @ z)
        zn = np.linalg.norm(z)
        if zn <= np.finfo(float).eps * max(1.0, np.linalg.norm(control_direction)) * x.size:
            raise ValueError("control direction has no usable orthogonal component")
        control = z * (norm_q / zn)
    return dict(y=y, b=b, m=m, response=r, gain=gain, q=q, h=h,
                cancel_off=h-q, matched_orth=h-control, control=control, no_response=y+b)


def _sigmoid(x):
    return np.exp(-np.logaddexp(0.0, -x))


def swiglu(u, w_gate, w_up, w_down):
    """Evaluate W_down (SiLU(W_gate u) * (W_up u))."""
    u, wg, wu, wd = (np.asarray(v, dtype=float) for v in (u, w_gate, w_up, w_down))
    if u.ndim != 1 or wg.ndim != 2 or wu.shape != wg.shape or wg.shape[1] != u.size or wd.ndim != 2 or wd.shape[1] != wg.shape[0]:
        raise ValueError("incompatible SwiGLU dimensions")
    if not all(np.isfinite(v).all() for v in (u, wg, wu, wd)):
        raise ValueError("inputs must be finite")
    g = wg @ u
    return wd @ ((g * _sigmoid(g)) * (wu @ u))


def jacobian_split(u, direction, w_gate, w_up, w_down):
    """Return the value and gate terms, holding any upstream normalization fixed."""
    u, a, wg, wu, wd = (np.asarray(v, dtype=float) for v in (u, direction, w_gate, w_up, w_down))
    swiglu(u, wg, wu, wd)  # Validate all weight dimensions and values.
    if a.shape != u.shape or not np.isfinite(a).all():
        raise ValueError("direction must be finite and match u")
    g, v = wg @ u, wu @ u
    s = _sigmoid(g)
    return wd @ ((g * s) * (wu @ a)), wd @ ((s * (1 + g * (1-s)) * (wg @ a)) * v)


def finite_difference(u, direction, w_gate, w_up, w_down, step=1e-5):
    """Central finite difference, returned as a vector for direct comparison."""
    if not np.isfinite(step) or step <= 0:
        raise ValueError("step must be positive and finite")
    u, a = np.asarray(u, dtype=float), np.asarray(direction, dtype=float)
    jacobian_split(u, a, w_gate, w_up, w_down)
    return (swiglu(u+step*a, w_gate, w_up, w_down) - swiglu(u-step*a, w_gate, w_up, w_down)) / (2*step)
