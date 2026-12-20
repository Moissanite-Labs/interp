# W18-A: partial Value-27 interval experiment

**Status: INCOMPLETE.** This artifact covers E1 only. The requested asymmetric quantization suite (E2), gain-weighted calibration (E3), held-out NLL, perplexity, KL, and arithmetic-accuracy measurements were not implemented or run. The 150-second runtime target and R4 parity have therefore been verified only for the partial E1 probe, not for W18-A as a whole. H2 and H3 remain untested; absence of a measurement is not a falsification.

The probe replays the same 150 D-ADD to W-SUB swaps as W16-A on each Qwen2.5-1.5B model. At fixed live edited final-layer input and live gate, it calculates `h0 = y27 + W_down(g_live * v_clean)` and `u = W_down(g_live * (v_live - v_clean))`, then evaluates `h0 + t*u` at five points. Unrestricted-vocabulary argmax is used. Both endpoint token-ID vectors must match the archived W16-A freeze and full vectors; otherwise the probe stops. The script uses the inherited pinned model files, CPU-only execution, deterministic algorithms, six intra-op threads and one inter-op thread.

| Model | t=0 | t=.25 | t=.5 | t=.75 | t=1 | Shared wins | Shared losses inside | Interior-only wins | Win-loss-win cases |
|---|---:|---:|---:|---:|---:|---:|---:|---|---:|
| Base | 63 | 53 | 46 | 38 | 30 | 30 | 0 | 0 | 0 |
| Instruct | 75 | 70 | 67 | 58 | 48 | 48 | 0 | 1 (index 55) | 0 |

Both curves are nonincreasing on the grid. Index 55 is among Instruct's ten previously predicted interior-only candidates; no interior-only wins fall outside the predicted sets. No win-loss-win pattern occurs at any grid point for either model. These are observed floating-point grid results, not a numerical proof for every real t; the mathematical affine-segment argument has its own tie and arithmetic assumptions.

## T1–T4 False-Bedrock Sieve

| T1 · Proposition / baseline | T2 · Variation or witness | T3 · Discriminator | T4 · Verdict |
|---|---|---|---|
| H1: endpoint-shared target wins survive throughout the sampled segment | 30/30 Base and 48/48 Instruct shared wins survive the three interior points | Exact same 150 swaps; endpoint argmax vectors replay W16-A | `CERTIFIED_BEDROCK` for the five sampled points only |
| H1: sampled winning sets contain no win-loss-win pattern | 0 Base and 0 Instruct cases | Five-point unrestricted-vocabulary argmax | `CERTIFIED_BEDROCK` on this grid only |
| H1: no candidate has an interior-only win | Instruct index 55 wins inside and loses at both endpoints; Base has none | Compare all five predictions to the 9/10 candidate sets | `FALSE_BEDROCK_SUSPECT` for the no-interior-win claim; no win is outside the candidate sets |
| H2: an equal-bit Gate/Value allocation improves held-out performance | No quantized models or held-out evaluations were run | Missing all allocations and random-layer control | `OPEN_BOUNDARY` / not tested |
| H3: gain-weighted clipping beats naive and raw-readout clipping out of sample | No clipping calibration or held-out evaluations were run | Missing calibration split and equal-budget comparisons | `OPEN_BOUNDARY` / not tested |

## Reproducibility and limitations

The partial probe has zero bare `assert` statements by AST inspection. Three separate guarded CPU executions using `-I -B`, `-I -O -B`, and `-I -B -W error` produced byte-identical JSON SHA-256 `e8cb67bd5b192059ecd093394eb1e71f0b02a863f723aa18d02a2a97a3bc4e8c`. Their completion timestamps in the inherited probe logger were 35.580, 35.606 and 32.355 seconds. All three used `--min-mem-gib 12 --timeout-seconds 300` without a GPU-idle requirement. This parity covers only E1. The JSON explicitly labels its scope as partial.

For the remaining work, bit accounting must include whatever common scale and zero-point metadata each quantizer stores, and the surgical allocation must explicitly assign every layer and both branches. The raw-readout and gain-weighted objectives include cross-output terms, so replacing them silently with a diagonal proxy would not evaluate the requested objective. None of these design notes constitutes an E2 or E3 result.
