#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Regenerate the data tables in CLOUD.md from saved CPU measurements."""
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import numpy as np

from probes import CASES
from report import PATH_CRITERIA, load


def kernel_table(data):
    checks = list(data["checks"].values())
    rates = data["geodesics_per_second"]
    rows = []
    for backend in ("c11", "numpy"):
        midpoint = max(f["midpoint"][backend]["max_cat_violation"] for f in checks)
        stats = [entry[backend] for family in checks for entry in family.values()]
        errors = [max(row[key] for row in stats) for key in
                  ("max_cat_violation", "max_directed_violation", "max_valuation_error", "max_affine_error")]
        rows.append([backend, *(f"{x:.3g}" for x in (midpoint, *errors)),
                     *(f"{rates[d][backend]:,.0f}" for d in ("2", "6"))])
    return table(["Kernel", "Midpoint", "All fractions", "Directed triangle",
                  "Valuation", "Affine volume", "2D/s", "6D/s"], rows)


def table(columns, rows):
    def row(values):
        return "| " + " | ".join(map(str, values)) + " |"

    return "\n".join([row(columns), row(["---"] + ["---:"]*(len(columns)-1)), *map(row, rows)])


def path_table(paths):
    rows = []
    for layer, panel in paths.items():
        for name in ("cloud", "geo", "lerp", "slerp"):
            r = panel[name]
            values = [f"{r[k]:.5g}" for k in (*PATH_CRITERIA, "cloud_mse", "volume_mae")]
            rows.append([layer, name, *values])
    return table(["Block", "Path", "E", "E16", "JS peak", "Entropy spike", "Excess NLL peak",
                  "Cloud MSE", "Volume MAE"], rows)


def steering_table(tasks):
    rows = []
    for name, task in tasks.items():
        panel = task["shift"]
        for arm in ("cloud", "fixed", "masked", "geo", "linear", "slerp"):
            if arm not in panel:
                continue
            r = panel[arm]
            both = [panel[key] for key in ("linear", "slerp")]
            win = all(r[k] < b[k] for b in both for k in ("kl", "neutral_kl"))
            decision = ("WIN" if win else "mixed") if arm not in ("linear", "slerp") else "–"
            values = [f"{r[k]:.6g}" for k in ("kl", "neutral_kl", "gap", "relative_norm")]
            label = f"cloud ({task['mu']:g})" if arm == "cloud" else arm
            rows.append([name, label, *values, f"{r['max_error']:.3g}", decision])
    return table(["Task", "Arm", "Masked KL", "Neutral KL", "Gap", "Relative norm",
                  "Max gain error", "Joint"], rows)


def packet_table(data):
    rows = []
    for run in data["runs"]:
        cells = [" ".join("–" if n is None else str(n) for n in run[key])
                 for key in ("exact", "wb", "consensus", "rs", "l2", "huber", "splice")]
        rows.append([run["m"], run["k"], run["radius"], run["requested"], *cells])
    return table(["m", "k", "r₆", "r₄", "Exact", "FP WB", "C11", "RS", "L2", "Huber", "Splice"], rows)


def pooled(tasks, case, arm):
    columns = next(iter(tasks.values()))["columns"]
    rows = np.vstack([t["cases"][case][arm]["by_prompt"] for t in tasks.values()])
    return dict(zip(columns, rows.mean(axis=0)))


def probe_table(tasks):
    rows = []
    for errors, m in CASES:
        case = f"{errors}/{m}"
        for arm in ("ksy", "l2", "fd"):
            r = pooled(tasks, case, arm)
            values = [f"{r[k]:.5g}" for k in r]
            rows.append([case, arm, *values])
    return table(["Faults", "Fit", "Curve", "Value", "Slope", "Curvature", "Step", "Gain error",
                  "Gain", "Masked KL", "Neutral KL", "No root"], rows)


def tables():
    yield kernel_table(load("cloud_kernel"))
    yield path_table(load("cloud_paths")["cloud_paths"])
    yield steering_table(load("cloud_steering")["cloud_steering"])
    yield packet_table(load("packets"))
    yield probe_table(load("probes")["probes"])


if __name__ == "__main__":
    print("\n\n".join(tables()))
