# SPDX-License-Identifier: MIT
"""Per-prompt activation interventions with a fixed training contrast subspace."""
import numpy as np

from decoder import softmax
from pullback import Chart, fisher, frame, unit


SHIFT = 0.5
RADIUS = 0.05
ARMS = ("linear", "slerp", "geo", "shuffled", "gradient", "diagonal", "rank_one", "one_step")


def steering_chart(model, ctx, layer, contrasts):
    origin = ctx.states[layer].astype(float)
    mean = contrasts.mean(axis=0)
    components = np.linalg.svd(contrasts - mean, full_matrices=False)[2][:4]
    vectors = [np.broadcast_to(v, origin.shape) for v in (mean, *components)]
    return Chart(model, ctx, layer, frame([*vectors, origin]))


def margin(z, labels):
    return z[..., labels[0]].astype(float) - z[..., labels[1]]


def solve(g, v):
    return np.linalg.solve(g, v[..., None])[..., 0]


def acceleration(chart, rows, x, z, metric, v):
    """Contract Gamma(v,v) via one additional directional second derivative."""
    tangent = np.einsum("bi,bid->bd", v, chart.basis[rows])
    j = chart.model.suffix(chart.ctx, chart.layer, rows, chart.embed(rows, x), tangent[:, None], True)
    p = softmax(z[:, 0].astype(float))
    dv = j[:, 1].astype(float)
    dv -= (p * dv).sum(axis=1, keepdims=True)
    # A constant offset in the second derivative vanishes against centered scores.
    h = j[:, 2].astype(float) + 0.5 * dv**2
    h -= (p * h).sum(axis=1, keepdims=True)
    lower = np.einsum("brv,bv->br", z[:, 1:], p * h)
    return -solve(metric, lower)


def geodesic_step(x, v, acc):
    # Second-order Taylor expansion of Exp_x. The outer integrator updates v.
    def step(t):
        t = t[:, None]
        return x + t * (v + 0.5 * t * acc)
    return step


def calibrate(chart, rows, curve, labels, target, estimate):
    """Search along the local curve. Verify the result with the full readout below."""
    weights = chart.model.embedding[labels]

    def residual(t):
        z = chart.evaluate(rows, curve(t), readout=weights)
        return z[:, 0, 0].astype(float) - z[:, 0, 1] - target

    lo = np.zeros(len(rows))
    hi = np.clip(estimate * 1.2, 1e-6, 0.5)
    for _ in range(14):
        missing = residual(hi) < 0
        if not missing.any():
            break
        hi[missing] = np.minimum(hi[missing] * 1.6, 0.5)
    for _ in range(19):
        t = (lo + hi) * 0.5
        below = residual(t) < 0
        lo = np.where(below, t, lo)
        hi = np.where(below, hi, t)
    return curve((lo + hi) * 0.5)


def norm_step(curve, n, radius):
    lo, hi = np.zeros(n), np.full(n, 2 * radius)
    for _ in range(40):
        mid = (lo + hi) / 2
        below = np.linalg.norm(curve(mid), axis=1) < radius
        lo = np.where(below, mid, lo)
        hi = np.where(below, hi, mid)
    return curve((lo + hi) * 0.5)


def integrate(chart, rows, labels, initial, budget):
    """Four re-evaluated natural-gradient steps with local exponential correction."""
    x = np.zeros((len(rows), chart.basis.shape[1]))
    target = margin(initial[:, 0], labels) + SHIFT
    for i in range(4):
        z = initial if i == 0 else chart.evaluate(rows, x, 1)
        g = fisher(z, x.shape[1], chart.ridge)
        grad = margin(z[:, 1:], labels)
        v = unit(solve(g, grad))
        curve = geodesic_step(x, v, acceleration(chart, rows, x, z, g, v))
        if budget == "norm":
            x = norm_step(curve, len(x), RADIUS * (i + 1) / 4)
        else:
            remaining = target - margin(z[:, 0], labels)
            estimate = remaining / (grad * v).sum(axis=1)
            if i < 3:
                x = curve(np.clip(estimate / (4 - i), 0, 0.05))
            else:
                x = calibrate(chart, rows, curve, labels, target, estimate)
    return x


def interventions(chart, rows, labels, z, budget):
    n, rank = chart.basis.shape[:2]
    grad = margin(z[:, 1:], labels)
    g = fisher(z, rank, chart.ridge)
    perm = np.roll(np.arange(rank), 1)
    eig, basis = np.linalg.eigh(g)
    top = basis[:, :, -1]
    coeff = (1 - chart.ridge / eig[:, -1:]) * (top * grad).sum(axis=1, keepdims=True)
    directions = {
        "linear": np.broadcast_to(np.eye(rank)[0], (n, rank)),
        "gradient": unit(grad),
        "diagonal": unit(grad / np.diagonal(g, axis1=1, axis2=2)),
        "rank_one": unit(grad - coeff * top),
        "one_step": unit(solve(g, grad)),
        "shuffled": unit(solve(g[:, perm][:, :, perm], grad)),
    }
    radial = np.einsum("bi,bri->br", chart.origin, chart.basis) / chart.scale[:, None]**2
    t = directions["linear"]
    directions["slerp"] = unit(t - (t * radial).sum(axis=1, keepdims=True) * radial)
    for arm in ARMS:
        if arm == "geo":
            yield arm, integrate(chart, rows, labels, z, budget), 0
            continue
        v = directions[arm]
        slope = (grad * v).sum(axis=1)
        if budget == "shift":
            v = np.where((slope < 0)[:, None], -v, v)

        def curve(step):
            a = step[:, None]
            if arm == "slerp":
                return (np.cos(a) - 1) * radial + np.sin(a) * v
            return a * v

        if budget == "shift":
            x = calibrate(chart, rows, curve, labels, margin(z[:, 0], labels) + SHIFT,
                          SHIFT / np.maximum(abs(slope), 1e-12))
            yield arm, x, int((slope < 0).sum())
        else:
            yield arm, norm_step(curve, n, RADIUS), 0


def kl(base, edited, mask):
    # Conditional distributions on the selected support, each renormalized separately.
    p, q = (softmax(arr[:, mask].astype(float)) for arr in (base, edited))
    return (p * (np.log(p) - np.log(q))).sum(axis=1)


def benchmark(model, ctx, layer, contrasts, labels, neutral):
    if len(set(labels)) != 2 or len(labels) != 2 or set(labels).intersection(neutral):
        raise ValueError("Expected distinct labels outside the neutral vocabulary")
    chart = steering_chart(model, ctx, layer, contrasts)
    n, rank = chart.basis.shape[:2]
    rows = np.arange(n)
    z = chart.evaluate(rows, np.zeros((n, rank)), 1)
    base = z[:, 0]
    mask = np.ones(base.shape[1], dtype=bool)
    mask[labels] = False
    initial = margin(base, labels)
    result = {"n": n, "initial_foil": int((initial < 0).sum()), "labels": labels}
    for budget in ("shift", "norm"):
        panel = {}
        for arm, x, reversed_count in interventions(chart, rows, labels, z, budget):
            edited = chart.evaluate(rows, x)[:, 0]
            final = margin(edited, labels)
            gain = final - initial
            cost = kl(base, edited, mask)
            other = kl(base, edited, neutral)
            radius = np.linalg.norm(x, axis=1)
            error = abs(gain - SHIFT) if budget == "shift" else abs(radius - RADIUS)
            tolerance = 1e-4 if budget == "shift" else 1e-10
            if not np.all(error < tolerance):
                raise ArithmeticError(f"{arm} {budget} unmatched at rows "
                                      f"{np.flatnonzero(error >= tolerance)} (max {error.max()})")
            panel[arm] = dict(gain=float(gain.mean()), kl=float(cost.mean()), neutral_kl=float(other.mean()),
                              efficiency=float(gain.mean() / cost.mean()), relative_norm=float(radius.mean()),
                              norm=float((radius * chart.scale).mean()),
                              flips=int(((initial < 0) & (final >= 0)).sum()),
                              reversed=reversed_count, max_error=float(error.max()),
                              by_prompt=np.column_stack([gain, cost, other, radius]).tolist())
        result[budget] = panel
    return result
