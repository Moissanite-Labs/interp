#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Regenerate the human-readable report from the two measured panels."""
import json
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
if __name__ == "__main__":
    sys.path.insert(0, str(HERE))

from steering import ARMS, RADIUS, SHIFT

PATH_ARMS = ("geo", "lerp", "slerp")
PATH_CRITERIA = ("energy", "refined_energy", "js_peak", "entropy_spike_peak", "nll_excess_peak")


def load(panel):
    return json.loads((HERE / "results" / (panel + ".json")).read_text())


def path_win(row):
    return all(row["geo"][metric] < min(row[a][metric] for a in ("lerp", "slerp"))
               for metric in PATH_CRITERIA)


def steering_win(panel):
    if max(panel[a]["max_error"] for a in ARMS) >= 1e-4:
        return False
    return all(panel["geo"]["efficiency"] > panel[a]["efficiency"] and
               panel["geo"]["kl"] < panel[a]["kl"] and
               panel["geo"]["neutral_kl"] < panel[a]["neutral_kl"] for a in ("linear", "slerp"))


def triple(row, key):
    return " / ".join(f"{row[arm][key]:.5g}" for arm in PATH_ARMS)


def render(paths, steering):
    lines = [
        "# SmolLM2-135M measurements",
        "",
        "See [Cloud paths, neutral steering and faulty probes](CLOUD.md) for the follow-up experiments.",
        "",
        "Each row covers the same 24 prompt pairs. Block indices start at zero. "
        "The first table measures the two-dimensional agreement and polarity slice. "
        "K is signed Gaussian curvature. Angles are in radians. The defect is the mean "
        "change in a transported unit vector. The last column compares point curvature "
        "with the half-size loop angle divided by its center-metric area.",
        "",
        "| Block | Median abs K | K > 0 | Median abs angle | Mean defect | Median abs K error |",
        "|---:|---:|---:|---:|---:|---:|",
    ]
    for layer, row in paths.items():
        c = row["curvature"]
        lines.append(f"| {layer} | {c['median_abs_K']:.5g} | {c['positive']}/24 | "
                     f"{c['median_abs_angle']:.5g} | {c['defect']:.5g} | {c['median_abs_K_half_error']:.5g} |")
    lines += [
        "", "## Endpoint plane paths", "",
        "Triples give means in **geodesic / LERP / SLERP** order. E uses eight midpoints. "
        "E16 remeasures the same polygons with twice the resolution, on the same time scale. "
        "Length ratios average paired ratios. Counts record strict improvements over both "
        "baselines on E16. The fit starts from the lower-energy baseline, so E alone is an in-sample check.",
        "",
        "| Block | E | E16 | Length | Geo/LERP | Geo/SLERP | E16 count |",
        "|---:|---|---|---|---:|---:|---:|",
    ]
    for layer, row in paths.items():
        lines.append(f"| {layer} | {triple(row, 'energy')} | {triple(row, 'refined_energy')} | "
                     f"{triple(row, 'length')} | {row['length_ratio_lerp']:.4f} | "
                     f"{row['length_ratio_slerp']:.4f} | {row['refined_energy_wins']}/24 |")
    lines += [
        "", "Interior peaks are computed per pair and then averaged, in nats. "
        "A path WIN requires strictly lower E, E16 and all three peak measures below versus both baselines. "
        "The [path data](results/paths.json) also contain interior means, symmetric KL and deviation.",
        "",
        "| Block | JS peak | Entropy spike | Excess NLL peak | Joint result |",
        "|---:|---|---|---|---|",
    ]
    for layer, row in paths.items():
        lines.append(f"| {layer} | {triple(row, 'js_peak')} | {triple(row, 'entropy_spike_peak')} | "
                     f"{triple(row, 'nll_excess_peak')} | {'WIN' if path_win(row) else 'mixed'} |")
    lines += [
        "", "## Steering after block 26", "",
        "Each task has eight training contrasts and 24 other prompts. KL excludes the target and foil. "
        "Neutral KL conditions on 20 separate continuation choices. Efficiency divides the mean "
        "target margin gain by mean KL. Flips are foil-to-target changes as a percentage of all prompts. "
        "The shift WIN requires strictly lower KL and neutral KL and higher efficiency than both "
        "linear and spherical steering at the same margin gain. These are descriptive comparisons.",
    ]
    for budget, heading in [("shift", f"Margin gain {SHIFT}"), ("norm", f"Displacement {100*RADIUS:g}% of the initial norm")]:
        lines += ["", "### " + heading, "",
                  "| Task | Method | Gain | KL | Neutral KL | Gain / KL | Norm | Flips |",
                  "|---|---|---:|---:|---:|---:|---:|---:|"]
        for task, row in steering.items():
            for arm in ARMS:
                s = row[budget][arm]
                lines.append(f"| {task} | {arm} | {s['gain']:.5g} | {s['kl']:.5g} | {s['neutral_kl']:.5g} | "
                             f"{s['efficiency']:.5g} | {s['norm']:.5g} | {100*s['flips']/row['n']:.1f}% |")
        err = max(row[budget][a]["max_error"] for row in steering.values() for a in ARMS)
        lines += ["", f"Maximum absolute {'margin' if budget == 'shift' else 'relative norm'} error was {err:.3g}."]
    lines += [
        "", "### Matched shift controls", "",
        "Counts give prompts with lower masked KL than both baselines. The last three columns give "
        "the share of the geodesic KL saving recovered by each simpler intervention relative to "
        "the better baseline mean. Values above 100% favor the simplification. A dash means the "
        "geodesic had no saving to recover.",
        "",
        "| Task | Joint result | Lower KL | Initially foil | Sign reversals linear / SLERP | Diagonal | Rank one | One step |",
        "|---|---|---:|---:|---:|---:|---:|---:|",
    ]
    for task, row in steering.items():
        s = row["shift"]
        better = min(s[a]["kl"] for a in ("linear", "slerp"))
        gain = better - s["geo"]["kl"]
        costs = [np.array(s[a]["by_prompt"])[:, 1] for a in ("geo", "linear", "slerp")]
        count = int((costs[0] < np.minimum(*costs[1:])).sum())
        shares = [f"{100*(better-s[a]['kl'])/gain:.2f}%" if gain > 0 else "–"
                  for a in ("diagonal", "rank_one", "one_step")]
        lines.append(f"| {task} | {'WIN' if steering_win(s) else 'mixed'} | {count}/24 | {row['initial_foil']}/24 | "
                     f"{s['linear']['reversed']} / {s['slerp']['reversed']} | " + " | ".join(shares) + " |")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    print(render(load("paths")["paths"], load("steering")["steering"]), end="")
