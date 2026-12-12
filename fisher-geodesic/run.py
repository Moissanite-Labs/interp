#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Reproduce the two SmolLM2 panels from a local, digest-checked checkpoint."""
import argparse
import os
from pathlib import Path
import resource
import sys
import tempfile
import time

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import numpy as np

from decoder import load_checkpoint, REVISION
from holdout import HOLDOUT
from native import Native
from paths import audit_layer
from records import encode
from prompts import PAIRS, TASKS, NEUTRAL

LAYERS = (2, 6, 10, 14, 18, 22, 26, 29)
STEER_LAYER = 26


def token(tokenizer, label):
    ids = tokenizer.encode(label).ids
    if len(ids) != 1:
        raise ValueError(f"Expected one token for {label!r}")
    return ids[0]


def contexts(model, tokenizer, texts, layers):
    return model.encode([tokenizer.encode(s).ids for s in texts], layers)


def contrasts(model, tokenizer, layers):
    axes = {}
    for name, (_, _, training, _) in TASKS.items():
        texts = [p for pair in training for p in pair]
        cache = contexts(model, tokenizer, texts, layers)
        axes[name] = {}
        for layer, h in cache.states.items():
            diff = h[::2].astype(float) - h[1::2]
            axes[name][layer] = diff
    return axes


def paths(model, tokenizer, axes, native):
    texts = [row[i] for i in (1, 2) for row in PAIRS]
    labels = np.array([[token(tokenizer, s) for s in row[-2:]] for row in PAIRS])
    ctx = contexts(model, tokenizer, texts, LAYERS)
    results = {}
    for layer in LAYERS:
        start = time.monotonic()
        concepts = [axes[name][layer].mean(axis=0) for name in ("agreement", "polarity")]
        report = audit_layer(model, ctx, layer, native, labels, concepts)
        results[str(layer)] = report
        print(f"block {layer}, {time.monotonic()-start:.1f}s, {peak_mib():.1f} MiB,",
              report["curvature"], "energy", [report[a]["energy"] for a in ("geo", "lerp", "slerp")],
              "refined", [report[a]["refined_energy"] for a in ("geo", "lerp", "slerp")], flush=True)
    return results


def steering(model, tokenizer, axes):
    from steering import benchmark, interventions, margin, SHIFT, steering_chart

    results = {}
    neutral = [token(tokenizer, s) for s in NEUTRAL]
    for name, (target, foil, _, calibration) in TASKS.items():
        labels = [token(tokenizer, s) for s in (target, foil)]
        # Audit the depth choice on a separate set, using only the two baselines.
        pilot = contexts(model, tokenizer, calibration, [22, STEER_LAYER])
        rows = np.arange(len(calibration))
        failures = {}
        for layer in (22, STEER_LAYER):
            chart = steering_chart(model, pilot, layer, axes[name][layer])
            z = chart.evaluate(rows, np.zeros((len(rows), chart.basis.shape[1])), 1)
            edits = interventions(chart, rows, labels, z, "shift")
            failures[str(layer)] = {}
            for _ in range(2):
                arm, x, _ = next(edits)
                gain = margin(chart.evaluate(rows, x)[:, 0], labels) - margin(z[:, 0], labels)
                failures[str(layer)][arm] = np.flatnonzero(abs(gain - SHIFT) >= 1e-4).tolist()
            edits.close()
            del z
        ctx = contexts(model, tokenizer, HOLDOUT[name], [STEER_LAYER])
        results[name] = benchmark(model, ctx, STEER_LAYER, axes[name][STEER_LAYER], labels, neutral)
        results[name]["calibration_failures"] = failures
        print(name, peak_mib(), {arm: values["max_error"] for arm, values in results[name]["shift"].items()}, flush=True)
    return results


def peak_mib():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024**2 if sys.platform == "darwin" else 1024)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("panel", choices=["paths", "steering"])
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if os.environ.get("CUDA_VISIBLE_DEVICES") != "" or os.environ.get("OPENBLAS_NUM_THREADS") != "1":
        parser.error("Set CUDA_VISIBLE_DEVICES='' and OPENBLAS_NUM_THREADS=1")
    model, tokenizer = load_checkpoint(args.checkpoint)
    if args.panel == "paths":
        with tempfile.TemporaryDirectory() as tmp:
            data = paths(model, tokenizer, contrasts(model, tokenizer, LAYERS), Native(Path(tmp)))
    else:
        data = steering(model, tokenizer, contrasts(model, tokenizer, [22, STEER_LAYER]))
    if peak_mib() >= 1.2 * 1024:
        raise MemoryError("Peak RSS exceeded the audit budget")
    report = dict(model="HuggingFaceTB/SmolLM2-135M", revision=REVISION, peak_MiB=peak_mib(), **{args.panel: data})
    args.output.write_text(encode(report))


if __name__ == "__main__":
    main()
