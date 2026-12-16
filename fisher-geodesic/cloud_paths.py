# SPDX-License-Identifier: MIT
"""Fit a path in the activation plane to a constant-speed SPD segment."""

import numpy as np

from cloud_lattice import distance, geodesic, volume
from paths import barriers, baselines, distribution, refined, summarize
from pullback import Chart, action, frame, relax


class CloudPenalty:
    """Squared distance from midpoint metrics to the ambient geodesic.

    The Fisher energy uses increments rather than velocities. Multiplying both
    terms by the edge count gives midpoint quadrature of half squared speed
    plus half squared distance to the target cloud.
    """

    def __init__(self, endpoints, edges):
        times = (np.arange(edges) + 0.5) / edges
        self.targets = geodesic(endpoints[:, :1], endpoints[:, 1:], times)
        self.white = np.linalg.inv(np.linalg.cholesky(self.targets))
        self.weight = 0.5 / edges**2

    def __call__(self, g, lower):
        w = self.white
        eig, q = np.linalg.eigh(w @ g @ w.swapaxes(-1, -2))
        if np.any(eig <= 0):
            raise ArithmeticError("unresolved midpoint cloud")
        log = np.log(eig)
        cost = 0.25 * self.weight * (log**2).sum(axis=-1)
        # d tr(log(H)^2)/dH = 2 log(H) H^-1. The two symmetric
        # terms of partial_k g_ij = lower_ki,j + lower_kj,i agree.
        dual = w.swapaxes(-1, -2) @ q
        score = (dual * (log / eig)[..., None, :]) @ dual.swapaxes(-1, -2)
        derivative = self.weight * np.einsum("...ij,...kij->...k", score, lower)
        return cost, derivative


def audit(model, ctx, layer, labels, native, edges=8, iterations=9):
    n = len(labels)
    a, b = np.split(ctx.states[layer][:2*n].astype(float), 2)
    chart = Chart(model, ctx, layer, frame([b - a, a]))
    line, sphere = baselines(chart, b, edges)
    endpoints = tuple(distribution(chart, line[:, i]) for i in (0, -1))
    g, _ = chart.geometry(line[:, [0, -1]])
    penalty = CloudPenalty(g, edges)
    paths, _ = relax(chart, native, line, sphere, iterations)
    fit, accepted = relax(chart, native, line, sphere, iterations, penalty=penalty)
    paths["cloud"] = fit["geo"]
    rows = {}
    for name, (points, _, _) in paths.items():
        # Remeasure pure Fisher energy even for the regularized fit.
        energy, _, mid, _ = action(chart, points)
        e16, _ = refined(chart, points)
        peaks = barriers(chart, points, endpoints, labels)
        stats = dict(energy=energy, refined_energy=e16,
                     js_peak=peaks["js_peak"], entropy_spike_peak=peaks["entropy_spike_peak"],
                     nll_excess_peak=peaks["nll_excess_peak"],
                     cloud_mse=(distance(penalty.targets, mid)**2).mean(axis=1),
                     volume_mae=abs(volume(mid) - volume(penalty.targets)).mean(axis=1))
        rows[name] = dict(**summarize(stats), by_pair=np.column_stack(list(stats.values())).tolist())
    return dict(accepted=accepted.tolist(), **rows)
