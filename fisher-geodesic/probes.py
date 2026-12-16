# SPDX-License-Identifier: MIT
"""Probe a fixed Fisher steering ray with faulty target-logit evaluations."""
import numpy as np
from numpy.polynomial import Polynomial

from ksy_packets import fit, scores
from pullback import fisher, unit
from steering import RADIUS, SHIFT, calibrate, kl, margin, solve

LIMIT = 0.25
DEGREE = 6
CASES = ((0, 8), (2, 10), (2, 8), (3, 9))
COLUMNS = ("curve_mae", "value_mae", "tangent_mae", "curvature_mae",
           "t_mae", "gain_mae", "gain", "kl", "neutral_kl", "no_root")


def read_jets(chart, labels, velocity, nodes):
    """Evaluate rank-one jets in the ray parameter, keeping just two logits.

    The last two axes are (value, first derivative, half second derivative)
    and (target, foil). Faults are injected before forming the margin.
    """
    rows = np.repeat(np.arange(len(velocity)), len(nodes))
    x = velocity[rows] * np.tile(nodes, len(velocity))[:, None]
    tangent = np.einsum("bi,bid->bd", velocity, chart.basis)
    z = chart.model.suffix(chart.ctx, chart.layer, rows, chart.embed(rows, x),
                           tangent[rows, None], second=True, readout=chart.model.embedding[labels])
    z = z.astype(float).reshape(len(velocity), len(nodes), 3, 2)
    z[:, :, 2] *= 0.5
    return z


def finite_difference(nodes, packets):
    """Centered value-only stencil, using its local interpolant for calibration."""
    m = len(nodes)
    center = slice(m // 2 - (2 if m % 2 == 0 else 1), m // 2 + 2)
    x = nodes[center]
    return Polynomial(np.linalg.solve(np.vander(x, len(x), increasing=True), packets[center, 0]))


def predict_step(poly):
    """First upward gain crossing, or best attainable gain in the probe window."""
    def feasible(p):
        return sorted(z.real for z in p.roots() if abs(z.imag) < 1e-9 and 0 <= z.real <= LIMIT)

    residual = poly - poly(0.) - SHIFT
    roots = feasible(residual)
    if roots:
        return roots[0], False
    candidates = [0., LIMIT, *feasible(residual.deriv())]
    return min(candidates, key=lambda t: abs(residual(t))), True


def summarize(columns, values):
    return {**dict(zip(columns, values.mean(axis=0).tolist())), "by_prompt": values.tolist()}


def benchmark(chart, labels, neutral, seed):
    """Use the same corrupted packets for all methods. Score with clean replays."""
    if len(labels) != 2 or len(set(labels)) != 2 or set(labels).intersection(neutral):
        raise ValueError("Expected distinct labels outside the neutral vocabulary")
    rng = np.random.default_rng(seed)
    n, rank = chart.basis.shape[:2]
    rows = np.arange(n)
    z = chart.evaluate(rows, np.zeros((n, rank)), 1)
    base = z[:, 0].copy()
    mask = np.ones(base.shape[1], dtype=bool)
    mask[labels] = False
    # Fix the direction before any faults, and span the original 5% norm budget.
    grad = margin(z[:, 1:], labels)
    velocity = unit(solve(fisher(z, rank, chart.ridge), grad)) * (RADIUS / LIMIT)
    del z

    def curve(t):
        return velocity * t[:, None]

    def score(x):
        edited = chart.evaluate(rows, x)[:, 0]
        gain = margin(edited, labels) - margin(base, labels)
        return gain, kl(base, edited, mask), kl(base, edited, neutral)

    # The clean reference and held-out probes are only used for scoring.
    initial = margin(base, labels)
    ref_x = calibrate(chart, rows, curve, labels, initial + SHIFT, SHIFT / (grad * velocity).sum(axis=1))
    ref_t = np.linalg.norm(ref_x, axis=1) * (LIMIT / RADIUS)
    ref_gain, ref_kl, ref_neutral = score(ref_x)
    if not np.all((ref_t <= LIMIT) & (abs(ref_gain - SHIFT) < 1e-4)):
        raise ArithmeticError("Unmatched clean calibration in probe window")
    ref_columns = ["t", "gain", "kl", "neutral_kl"]
    reference = summarize(ref_columns, np.column_stack([ref_t, ref_gain, ref_kl, ref_neutral]))
    # Midpoints of 32 equal bins never coincide with any of the training grids.
    grid = LIMIT * ((np.arange(32) + 0.5) / 16 - 1)
    clean = margin(read_jets(chart, labels, velocity, np.r_[0., grid]), [0, 1])
    cases = {}
    for errors, count in CASES:
        nodes = np.linspace(-LIMIT, LIMIT, count)
        logits = read_jets(chart, labels, velocity, nodes)
        bad = np.array([rng.choice(count, errors, replace=False) for _ in rows])
        logits[rows[:, None], bad, :, 0] *= 10.
        packets = margin(logits, [0, 1])
        case = {"corrupted": bad.tolist()}
        for arm, method in (("ksy", "consensus"), ("l2", "l2"), ("fd", None)):
            estimates = []
            flagged = []
            for y in packets:
                p = (finite_difference(nodes, y) if method is None else
                     Polynomial(fit(nodes, y, DEGREE, errors=errors, method=method)))
                estimates.append([*predict_step(p), p(0.), p.deriv()(0.), p.deriv(2)(0.), *p(grid)])
                if arm == "ksy" and errors:
                    flagged.append(np.argsort(scores(nodes, y, p.coef))[-errors:])
            if flagged:
                case["flagged"] = np.asarray(flagged).tolist()
                case["correct_sets"] = int(np.all(np.sort(flagged) == np.sort(bad), axis=1).sum())
            values = np.asarray(estimates)
            t, missing, value, tangent, curvature = values[:, :5].T
            gain, cost, other = score(curve(t))
            data = np.column_stack([
                abs(values[:, 5:] - clean[:, 1:, 0]).mean(axis=1),
                abs(value - clean[:, 0, 0]), abs(tangent - clean[:, 0, 1]),
                abs(curvature - 2 * clean[:, 0, 2]), abs(t - ref_t), abs(gain - SHIFT),
                gain, cost, other, missing,
            ])
            case[arm] = summarize(COLUMNS, data)
        cases[f"{errors}/{count}"] = case
    return dict(n=n, seed=int(seed), degree=DEGREE, t_max=LIMIT, columns=list(COLUMNS),
                reference_columns=ref_columns, reference=reference, cases=cases)
