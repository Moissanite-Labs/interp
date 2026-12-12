# SPDX-License-Identifier: MIT
"""Matched-margin steering with a directed gap in neutral logit space."""

import numpy as np

from cloud_lattice import gap
from decoder import softmax
from pullback import fisher, unit
from steering import SHIFT, calibrate, interventions, kl, margin, solve

MU = 2.0
GRID = (0.25, 0.5, 1., 2., 4.)


def neutral_edit(base, edited):
    """Precision diag(p) on logits modulo constants, using the baseline gauge."""
    p = softmax(base.astype(float))
    delta = edited.astype(float) - base
    return p, delta - (p * delta).sum(axis=-1, keepdims=True)


def neutral_gap(base, edited):
    """Volume added by the rank-one cloud of centered logit displacements."""
    p, delta = neutral_edit(base, edited)
    # Whiten both clouds by diag(sqrt(p)), avoiding 1/p for rare tokens.
    neutral = np.eye(p.shape[-1])
    u = np.sqrt(p) * delta
    steered = neutral + u[:, :, None] * u[:, None, :]
    return gap(steered, neutral)


def variation(base, z, mask, neutral, mu, ridge):
    """Gradient of KL + mu Delta and a damped Fisher approximation to its Hessian."""
    task = z[:, :, mask]
    diff = softmax(task[:, 0].astype(float)) - softmax(base[:, mask].astype(float))
    grad = np.einsum("biv,bv->bi", task[:, 1:], diff)
    metric = fisher(task, z.shape[1] - 1, ridge)
    # Matrix determinant lemma: Delta = log(1 + delta^T diag(p) delta)/2.
    # This computes its exact derivative without differentiating singular vectors.
    p, delta = neutral_edit(base[:, neutral], z[:, 0, neutral])
    jac = z[:, 1:, neutral].astype(float)
    jac -= (p[:, None, :] * jac).sum(axis=-1, keepdims=True)
    factor = mu / (1 + (p * delta**2).sum(axis=1))
    grad += factor[:, None] * np.einsum("biv,bv->bi", jac, p * delta)
    metric += factor[:, None, None] * ((p[:, None, :] * jac) @ jac.swapaxes(1, 2))
    return grad, metric


def steer(chart, rows, labels, neutral, mask, base, mu=MU, steps=5):
    """Sequential constrained quadratic steps followed by exact-ray calibration."""
    if not np.isfinite(mu) or mu < 0 or steps < 1:
        raise ValueError("expected nonnegative penalty and at least one step")
    x = np.zeros((len(rows), chart.basis.shape[1]))
    target = margin(base, labels) + SHIFT
    for _ in range(steps):
        z = chart.evaluate(rows, x, 1)
        gradient, metric = variation(base, z, mask, neutral, mu, chart.ridge)
        a = margin(z[:, 1:], labels)
        remaining = target - margin(z[:, 0], labels)
        # Minimize the local quadratic subject to a . step = remaining.
        descent, normal = -solve(metric, gradient), solve(metric, a)
        denom = (normal * a).sum(axis=1)
        if np.any(denom <= 0):
            raise ArithmeticError("no margin direction")
        multiplier = (remaining - (a * descent).sum(axis=1)) / denom
        step = descent + multiplier[:, None] * normal
        x += step * (0.05 / np.maximum(0.05, np.linalg.norm(step, axis=1)))[:, None]
    direction = unit(x)
    return calibrate(chart, rows, lambda t: t[:, None] * direction, labels,
                     target, np.linalg.norm(x, axis=1))


def _panel(chart, labels, neutral, penalties, baselines):
    if len(set(labels)) != 2 or len(labels) != 2 or set(labels).intersection(neutral):
        raise ValueError("expected distinct labels outside the neutral vocabulary")
    n, rank = chart.basis.shape[:2]
    rows = np.arange(n)
    z = chart.evaluate(rows, np.zeros((n, rank)), 1)
    base = z[:, 0].copy()
    mask = np.ones(base.shape[1], dtype=bool)
    mask[labels] = False
    controls = interventions(chart, rows, labels, z, "shift")
    edits = {}
    for name, x, _ in controls:
        if name in baselines:
            edits[name] = x
        if len(edits) == len(baselines):
            break
    controls.close()
    del z
    for name, mu in penalties.items():
        edits[name] = np.concatenate([steer(chart, r, labels, neutral, mask, base[r], mu)
                                      for r in np.array_split(rows, (n + 7) // 8)])
    panel = {}
    for name, x in edits.items():
        edited = chart.evaluate(rows, x)[:, 0]
        gain = margin(edited, labels) - margin(base, labels)
        error = abs(gain - SHIFT).max()
        if not error < 1e-4:
            raise ArithmeticError(f"{name} unmatched by {error}")
        cost = kl(base, edited, mask)
        other = kl(base, edited, neutral)
        excess = neutral_gap(base[:, neutral], edited[:, neutral])
        radius = np.linalg.norm(x, axis=1)
        metrics = dict(gain=gain, kl=cost, neutral_kl=other, relative_norm=radius, gap=excess)
        panel[name] = dict(**{key: float(value.mean()) for key, value in metrics.items()},
                           max_error=float(error), by_prompt=np.column_stack(list(metrics.values())).tolist())
    return panel


def select_weight(pilot):
    """Minimize the worse KL ratio to the better baseline on calibration prompts."""
    keys = ("kl", "neutral_kl")
    best = {k: min(pilot[a][k] for a in ("linear", "slerp")) for k in keys}
    if min(best.values()) <= 0:
        raise ValueError("calibration requires positive baseline costs")
    return min(GRID, key=lambda mu: max(pilot[str(mu)][k] / best[k] for k in keys))


def benchmark(chart, labels, neutral, *, calibration=None):
    """Replay the original arms and compare with fixed and calibrated penalties."""
    pilot = None
    mu = MU
    if calibration is not None:
        pilot = _panel(calibration, labels, neutral, {str(w): w for w in GRID}, ("linear", "slerp"))
        mu = select_weight(pilot)
    weights = {"masked": 0., "cloud": mu}
    if mu != MU:
        weights["fixed"] = MU
    panel = _panel(chart, labels, neutral, weights, ("linear", "slerp", "geo"))
    return dict(n=len(chart.origin), labels=labels, mu=mu, shift=panel, calibration=pilot)
