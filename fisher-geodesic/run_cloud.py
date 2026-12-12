#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Run one CPU panel against the same checkpoint and prompt order as run.py."""
import argparse
import os
from pathlib import Path
import sys
import tempfile
import time

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import numpy as np

from decoder import load_checkpoint, REVISION
from holdout import HOLDOUT
from native import Native
from prompts import NEUTRAL, PAIRS, TASKS
from records import encode
from run import LAYERS, STEER_LAYER, contexts, contrasts, peak_mib, token
from steering import steering_chart


def paths(model, tokenizer):
    from cloud_paths import audit

    texts = [row[i] for i in (1, 2) for row in PAIRS]
    labels = np.array([[token(tokenizer, s) for s in row[-2:]] for row in PAIRS])
    ctx = contexts(model, tokenizer, texts, LAYERS)
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        native = Native(Path(tmp))
        for layer in LAYERS:
            start = time.monotonic()
            report = audit(model, ctx, layer, labels, native)
            results[str(layer)] = report
            print(f"block {layer}, {time.monotonic()-start:.1f}s, {peak_mib():.1f} MiB",
                  {arm: report[arm]["refined_energy"] for arm in ("geo", "lerp", "slerp", "cloud")},
                  flush=True)
    return results


def tasks(model, tokenizer, panel):
    if panel == "probes":
        from probes import benchmark
    else:
        from cloud_steering import benchmark

    axes = contrasts(model, tokenizer, [STEER_LAYER])
    results = {}
    neutral = [token(tokenizer, s) for s in NEUTRAL]
    for index, (name, (target, foil, _, pilot)) in enumerate(TASKS.items()):
        labels = [token(tokenizer, s) for s in (target, foil)]
        ctx = contexts(model, tokenizer, HOLDOUT[name], [STEER_LAYER])
        chart = steering_chart(model, ctx, STEER_LAYER, axes[name][STEER_LAYER])
        if panel == "probes":
            options = {"seed": 1200 + index}
        else:
            calibration = contexts(model, tokenizer, pilot, [STEER_LAYER])
            options = {"calibration": steering_chart(model, calibration, STEER_LAYER, axes[name][STEER_LAYER])}
        results[name] = benchmark(chart, labels, neutral, **options)
        print(name, peak_mib(), flush=True)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("panel", choices=["cloud_paths", "cloud_steering", "probes"])
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    for key, value in dict(CUDA_VISIBLE_DEVICES="", OPENBLAS_NUM_THREADS="1",
                           OMP_NUM_THREADS="2", PYTHONDONTWRITEBYTECODE="1").items():
        if os.environ.get(key) != value:
            parser.error(f"set {key}={value!r}")
    model, tokenizer = load_checkpoint(args.checkpoint)
    if model.layers != 30:
        raise ValueError("expected 30 decoder blocks")
    data = paths(model, tokenizer) if args.panel == "cloud_paths" else tasks(model, tokenizer, args.panel)
    if peak_mib() >= 1.2 * 1024:
        raise MemoryError("peak RSS exceeded the audit budget")
    args.output.write_text(encode(dict(model="HuggingFaceTB/SmolLM2-135M", revision=REVISION,
                                       peak_MiB=peak_mib(), **{args.panel: data})))


if __name__ == "__main__":
    main()
