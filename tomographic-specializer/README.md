# Tomographic Specializer

This study compares post-training weight changes in Inkling-2-Mini and
asks whether an Inkling-derived allocation prior helps LoRA on dense
Qwen2.5-0.5B. The committed code can be tested offline on synthetic inputs.
**The full checkpoint audit and corrected transfer experiment remain to
be rerun.**

## Direction 1: checkpoint tomography

A historical scan reports 1,244 tensors per checkpoint. The available
summary records Q > K > O > V and forget > gain > down in both folds.
These are descriptive mean orderings on this checkpoint pair, not
statistical or causal laws. Router correlations use different expert
shift metrics across formats and are exploratory, not an inferential
24/24 result. See [mechanistic analysis](docs/MECHANISTIC_ANALYSIS.md).

The auditor now checks the report digest and observed token-fold counts,
rejects missing or failed required orderings, validates blueprint weights,
and only writes a blueprint when the gates and any requested mutation
checks pass. A digest validates consistency with the supplied report, not
independent provenance of its inputs.

## Direction 2: historical CPU pilot

The saved 20-step, three-seed pilot reported test answer NLLs of 0.6431
(uniform), 0.6437 (prior), and 0.6448 (inverted). The historical script
digest does not match reviewed source, the old consumer did not apply
the depth curve, and generation was disabled. This is not a result for the
corrected implementation, an equivalence test, or an exact-match result.
The smallest raw arm-to-arm p-value (0.02995) does not survive Holm
correction over three tests (adjusted p ≈ 0.08985).

The new consumer recognizes the old depth endpoints as well as the new
named bands. It reports raw and Holm-adjusted p-values separately and
does not run exact-match tests when generation is disabled.

Unmodified legacy JSON and its limits are documented in
[results/historical](results/historical/README.md).

## Reproduce

```bash
# Direction 1: full tomography (requires both safetensors checkpoints)
python3 src/tomographic_specializer_engine.py \
    --base /path/to/Inkling-2-Mini-Base.safetensors \
    --post /path/to/Inkling-2-Mini.safetensors \
    --tokenizer /path/to/tokenizer.json \
    --out-dir ./run_dir1

# Direction 1: audit the report
python3 src/deterministic_auditor.py \
    --report ./run_dir1/TOMOGRAPHY_DISCOVERY_REPORT.json \
    --out-dir ./run_dir1/audit

# Direction 1: metric-basis deconfounding
python3 src/deconfound_gini.py \
    --base /path/to/Inkling-2-Mini-Base.safetensors \
    --post /path/to/Inkling-2-Mini.safetensors \
    --report ./run_dir1/TOMOGRAPHY_DISCOVERY_REPORT.json

# Direction 1: self-test (synthetic, no model needed)
python3 src/tomographic_specializer_engine.py --self-test --out-dir /tmp/st

# Direction 2: transfer test (requires Qwen2.5-0.5B + GSM8K)
python3 src/whitebox_specializer_transfer.py \
    --model-path Qwen/Qwen2.5-0.5B \
    --train-parquet /path/to/gsm8k-train.parquet \
    --test-parquet /path/to/gsm8k-test.parquet \
    --blueprint ./run_dir1/audit/INKLING2_SPECIALIZATION_BLUEPRINT.json \
    --out-dir ./run_dir2

# Direction 2: self-test (synthetic, CPU-only)
python3 src/whitebox_specializer_transfer.py --self-test \
    --blueprint results/historical/inkling2_specialization_blueprint.json --out-dir /tmp/st2
```

## Offline regression

Requires NumPy, SciPy and PyTorch. Run `python3 -B tests/test_review_regressions.py`
from this directory. The tests use a synthetic checkpoint twin and the
preserved pilot solely to check the analysis code, not to recreate runs.
