# SPDX-License-Identifier: MIT
"""Paired path audit. The donor supplies a last-token endpoint, never its prefix."""
import numpy as np

from decoder import softmax
from pullback import Chart, frame, loops, relax


def baselines(chart, donor, segments):
    # Coordinates in span(donor - source, source), scaled by ||source||.
    def coords(h):
        return np.einsum("bd,bid->bi", h, chart.basis) / chart.scale[:, None]**2

    start, end = coords(chart.origin)[:, None], coords(donor)[:, None]
    radius = np.linalg.norm(end, axis=-1, keepdims=True)
    cos = (start * end).sum(axis=-1, keepdims=True) / radius
    angle = np.arccos(cos.clip(-1, 1))
    if np.any(np.abs(np.sin(angle)) < 1e-10):
        raise ValueError("SLERP requires non-collinear endpoints")
    t = np.linspace(0, 1, segments + 1)[None, :, None]
    rotation = (start * np.sin((1 - t) * angle) + (end / radius) * np.sin(t * angle)) / np.sin(angle)
    slerp = rotation * (1 - t + t * radius) - start
    lerp = t * (end - start)
    slerp[:, [0, -1]] = lerp[:, [0, -1]]
    return lerp, slerp


def distribution(chart, x):
    z = chart.evaluate(np.arange(len(x)), x)[:, 0]
    return softmax(z.astype(float))


def entropy(p):
    return -(p * np.log(p)).sum(axis=-1)


def barriers(chart, path, endpoints, labels):
    """Excess over the time-matched endpoint reference. Natural logarithms."""
    a, b = endpoints
    n, width, _ = path.shape
    rows = np.arange(n)
    ha, hb = entropy(a), entropy(b)
    la = -np.log(a[rows, labels[:, 0]])
    lb = -np.log(b[rows, labels[:, 1]])
    samples = []
    for i in range(1, width - 1):
        t = i / (width - 1)
        p = distribution(chart, path[:, i])
        q = (1 - t) * a + t * b
        h = entropy(p)
        js = entropy((p + q) / 2) - 0.5 * (h + entropy(q))
        skl = 0.5 * ((p - q) * (np.log(p) - np.log(q))).sum(axis=1)
        spike = np.maximum(h - (1 - t) * ha - t * hb, 0.)
        loss = -(1 - t) * np.log(p[rows, labels[:, 0]]) - t * np.log(p[rows, labels[:, 1]])
        nll = loss - (1 - t) * la - t * lb
        samples.append([js, skl, spike, nll])
    metrics = {}
    for name, values in zip(("js", "sym_kl", "entropy_spike", "nll_excess"), np.transpose(samples, (1, 0, 2))):
        metrics[name + "_peak"] = values.max(axis=0)
        metrics[name + "_mean"] = values.mean(axis=0)
    return metrics


def refined(chart, path):
    """Audit quadrature error on the same polygon with twice as many edges."""
    edge = np.diff(path, axis=1)
    n, m, _ = edge.shape
    offsets = np.array([0.25, 0.75])[None, None, :, None]
    points = (path[:, :-1, None] + offsets * edge[:, :, None]).reshape(-1, 2)
    tangent = np.repeat(edge.reshape(-1, 2), 2, axis=0)
    rows = np.repeat(np.arange(n), 2 * m)
    speeds = []
    for i in range(0, len(rows), 48):
        sl = slice(i, i + 48)
        r = rows[sl]
        v = np.einsum("bi,bid->bd", tangent[sl], chart.basis[r])
        z = chart.model.suffix(chart.ctx, chart.layer, r, chart.embed(r, points[sl]), v[:, None])
        p = softmax(z[:, 0].astype(float))
        jvp = z[:, 1].astype(float)
        jvp -= (p * jvp).sum(axis=1, keepdims=True)
        speeds.append((p * jvp**2).sum(axis=1) + chart.ridge * (tangent[sl]**2).sum(axis=1))
    speed = np.concatenate(speeds).reshape(n, -1)
    # Use the original time normalization so refined and original E agree for constant g.
    return speed.sum(axis=1) / 4, np.sqrt(speed).sum(axis=1) / 2


def summarize(metrics):
    return {key: float(np.mean(values)) for key, values in metrics.items()}


def audit_layer(model, ctx, layer, native, labels, concepts, segments=8, iterations=9):
    n = len(labels)
    a, b = (x.astype(float) for x in np.split(ctx.states[layer][:2*n], 2))
    chart = Chart(model, ctx, layer, frame([b - a, a]))
    lerp, slerp = baselines(chart, b, segments)
    paths, accepted = relax(chart, native, lerp, slerp, iterations)
    endpoints = tuple(distribution(chart, lerp[:, i]) for i in (0, -1))
    axes = frame([np.broadcast_to(v, a.shape) for v in concepts])
    curvature = loops(Chart(model, ctx, layer, axes))
    k = curvature["K"]
    report = {
        "curvature": {**summarize(curvature), "median_abs_K": float(np.median(abs(k))),
                      "positive": int((k > 0).sum()),
                      "median_abs_angle": float(np.median(abs(curvature["angle"]))),
                      "median_abs_K_half_error": float(np.median(abs(k - curvature["half_density"])))},
        "accepted": float(accepted.mean()),
    }
    all_metrics = {}
    for name, (path, energy, length) in paths.items():
        e2, l2 = refined(chart, path)
        stats = dict(energy=energy, length=length, refined_energy=e2, refined_length=l2,
                     deviation=np.linalg.norm(path - lerp, axis=2).max(axis=1))
        stats.update(barriers(chart, path, endpoints, labels))
        all_metrics[name] = stats
        report[name] = summarize(stats)
    for baseline in ("lerp", "slerp"):
        report["length_ratio_" + baseline] = float((paths["geo"][2] / paths[baseline][2]).mean())
    for key in ("energy", "length", "refined_energy", "refined_length", "js_peak", "entropy_spike_peak", "nll_excess_peak"):
        best = np.minimum(all_metrics["lerp"][key], all_metrics["slerp"][key])
        report[key + "_wins"] = int((all_metrics["geo"][key] < best).sum())
    report["by_pair"] = np.column_stack([k, curvature["angle"], curvature["half_angle"], accepted,
                                        *(all_metrics[arm][key] for arm in paths
                                          for key in ("energy", "refined_energy", "length", "js_peak"))]).tolist()
    return report
