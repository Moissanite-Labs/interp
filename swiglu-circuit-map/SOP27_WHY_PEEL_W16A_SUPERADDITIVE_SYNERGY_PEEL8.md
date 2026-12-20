# SOP-27 W16-A · Superadditivity at h23

## Result and scope

At the original coefficients, the full edit reproduces W14-A: 30/150 and 48/150 target-word wins, with zero for either component alone. The word-target versus source-word interaction is +2.818/+3.988 logits (B/I). However, the energy-matched parallel component alone produces 70/93 wins, respectively. Therefore, the aggregate win count does not require two simultaneous channels at equal total edit energy. The original-amplitude interaction remains real: this control does not make the model linear or establish that energy alone explains individual outcomes.

The apparent sample size is 150 ordered source-to-target swaps on 25 eligible subtraction prompts, not 150 independent prompts. The input-side donors are ADD centroids; recipients are spoken-word subtraction prompts. Prefix keys and values remain native; interventions change the final-token state at h23. All layers are zero-indexed. The exact W14-A basis is 30 raw unembedding rows: 10 digits, 10 spaced words and 10 bare words. This resolves the question’s 20-token description in favor of exact replay. Source tokens, model hashes, answer IDs, swaps and per-case output IDs are in the JSON.

W14-A parity is checked for the full, parallel and perpendicular edits against every original unrestricted-vocabulary argmax, for each model. The mean margin is target-word minus original-word, measured at final logits; the separate target-word minus original-digit contrast is also in the JSON. A digit hijack below means the target digit, matching W14-A; the original-answer count means the original word, not the original digit.

## T1 and T2 · Scaling and directional controls

Cells give target-word wins / target-digit hijacks / original-word outputs, followed by mean target-minus-original-word logit. `energy_matched` uses each swap’s full-vector norm. The two random controls match the norm of the replaced component separately for each swap. One fixed-seed random draw is tested; it is not a distributional estimate.

| Edit | Base | Instruct |
|---|---:|---:|
| `clean` | 0/0/150 ; -9.159 | 0/0/150 ; -10.579 |
| `full` | 30/0/114 ; -2.738 | 48/0/91 ; -1.817 |
| `par` | 0/0/150 ; -6.471 | 0/0/150 ; -7.052 |
| `perp` | 0/0/150 ; -8.244 | 0/0/150 ; -9.332 |
| `par_0.5` | 0/0/150 ; -8.246 | 0/0/150 ; -9.409 |
| `par_1.0` | 0/0/150 ; -6.471 | 0/0/150 ; -7.052 |
| `par_1.5` | 18/0/129 ; -3.302 | 29/0/113 ; -2.808 |
| `par_2.0` | 76/0/61 ; +0.642 | 102/0/30 ; +2.177 |
| `par_3.0` | 127/0/9 ; +5.647 | 130/0/4 ; +7.313 |
| `par_energy_matched` | 70/0/65 ; +0.367 | 93/0/37 ; +1.932 |
| `perp_0.5` | 0/0/150 ; -8.838 | 0/0/150 ; -10.165 |
| `perp_1.0` | 0/0/150 ; -8.244 | 0/0/150 ; -9.332 |
| `perp_1.5` | 1/0/149 ; -7.075 | 3/0/146 ; -7.658 |
| `perp_2.0` | 8/0/133 ; -5.395 | 14/0/126 ; -5.606 |
| `perp_3.0` | 29/0/92 ; -2.957 | 34/0/95 ; -3.040 |
| `perp_energy_matched` | 0/0/150 ; -7.959 | 0/0/150 ; -8.930 |
| `par_random_perp` | 0/0/150 ; -6.296 | 1/0/149 ; -6.671 |
| `random_par_perp` | 0/0/150 ; -8.101 | 0/0/149 ; -8.948 |

Energy in the parallel component: 26.003% / 25.672% (B/I). The full and energy-matched parallel win sets overlap in 26 / 44 cases; full-only wins are 4 / 4, and matched-parallel-only wins are 44 / 49. Thus the matched count does not reproduce the same cases. The energy-matched perpendicular component yields no wins, and the random controls differ from the matched parallel edit: norm alone is not a complete explanation.

## T2 · Layer and sublayer trajectories

The four trajectories are clean, full, parallel, perpendicular. The interaction is full − parallel − perpendicular + clean, evaluated per swap and then averaged. Each intermediate lens applies the model’s final RMS normalization and the target-minus-original-word readout to that intermediate state. These are diagnostic lens scores, not actual intermediate output logits. The final_ln row instead reads the normalized final state directly. The raw residual projection and target-word-versus-original-digit lens are also recorded in the JSON. A change between adjacent rows includes propagation of earlier interaction, so it is not by itself a unique attribution of where the interaction was created.

| Stage | B interaction | I interaction |
|---|---:|---:|
| attn_24 | +0.043 | +0.007 |
| mlp_24 | +0.556 | +0.613 |
| attn_25 | +0.513 | +0.558 |
| mlp_25 | +1.350 | +1.491 |
| attn_26 | +1.185 | +1.318 |
| mlp_26 | +4.255 | +4.591 |
| attn_27 | +3.419 | +3.770 |
| mlp_27 | +2.818 | +3.988 |
| final_ln | +2.818 | +3.988 |

The largest positive adjacent lens increment is at MLP26 in both models, while MLP27 reduces the interaction. Lens increments do not isolate causal contributions; the clean-output interventions below provide the complementary causal test.

## T3 · Output, gate and value freezes

For each schedule, outputs at the final token in the indicated layers are replaced with the corresponding clean-trajectory outputs while the remaining computation stays live. Gate freezes use SiLU(gate projection); value freezes use the up projection. For every schedule all four input edits are rerun under the same freeze, so its interaction is a valid four-point contrast within that altered system. The clean trajectory is native for these freezes. Cells show wins / target-digit hijacks / original-word outputs; final column is the altered-system word-margin interaction.

| Freeze | Base counts ; interaction | Instruct counts ; interaction |
|---|---:|---:|
| attn all | 33/0/111 ; -2.566 ; +2.882 | 52/0/86 ; -1.585 ; +4.034 |
| attn 24 | 30/0/115 ; -2.756 ; +2.796 | 50/0/89 ; -1.832 ; +3.956 |
| attn 25 | 30/0/114 ; -2.695 ; +2.819 | 48/0/91 ; -1.771 ; +3.975 |
| attn 26 | 31/0/113 ; -2.697 ; +2.843 | 49/0/89 ; -1.768 ; +4.007 |
| attn 27 | 32/0/112 ; -2.647 ; +2.874 | 50/0/88 ; -1.687 ; +4.057 |
| mlp all | 0/0/144 ; -4.477 ; +0.000 | 0/0/149 ; -4.717 ; -0.003 |
| mlp 24 | 7/0/143 ; -4.594 ; +1.237 | 17/0/131 ; -4.329 ; +1.780 |
| mlp 25 | 28/0/118 ; -2.771 ; +2.117 | 50/0/89 ; -1.531 ; +2.950 |
| mlp 26 | 1/0/149 ; -5.085 ; +0.771 | 3/0/146 ; -5.076 ; +1.171 |
| mlp 27 | 63/0/54 ; +0.760 ; +3.035 | 78/0/46 ; +1.495 ; +3.820 |
| gate all | 0/0/150 ; -6.659 ; +0.011 | 0/0/150 ; -7.418 ; +0.027 |
| gate 24 | 7/0/142 ; -4.880 ; +1.454 | 19/0/126 ; -4.703 ; +2.130 |
| gate 25 | 16/0/132 ; -4.122 ; +1.799 | 33/0/112 ; -3.312 ; +2.716 |
| gate 26 | 2/0/147 ; -5.201 ; +0.844 | 5/0/141 ; -5.272 ; +1.251 |
| gate 27 | 21/0/125 ; -3.360 ; +1.609 | 30/0/116 ; -3.406 ; +2.039 |
| value all | 35/0/109 ; -1.886 ; +1.189 | 42/0/93 ; -1.031 ; +1.733 |
| value 24 | 28/0/111 ; -2.822 ; +2.433 | 50/0/82 ; -1.805 ; +3.477 |
| value 25 | 21/0/126 ; -3.395 ; +2.042 | 41/0/101 ; -2.692 ; +2.924 |
| value 26 | 21/0/127 ; -3.543 ; +2.214 | 34/0/111 ; -2.787 ; +3.266 |
| value 27 | 63/0/72 ; -0.479 ; +3.115 | 75/0/56 ; +0.645 ; +4.334 |

Freezing all MLP outputs nearly eliminates interaction and all target-word wins; freezing all attention outputs does not. Freezing MLP26 alone leaves +0.771 / +1.171 of +2.818 / +3.988 interaction, removing the majority in both models. This is an intervention on a distributed computation, not an additive causal percentage: interventions can alter downstream interactions. Gate and value freezes differ, but a gate freeze also changes the input to subsequent layers; it does not prove a single local bilinear term is necessary in the natural computation.

For the synthetic splits, the full, parallel, perpendicular and clean input states are each rerun with gate and value activations forcibly taken from separately computed single-component trajectories, at each of layers 24–27. The full-input result and the resulting altered-system four-point interaction are below. These external trajectories are held fixed as sources for all four split runs, so the split clean run is not the original native clean run. The residual path remains live; this is a cross-routing sufficiency probe, not a proof of exclusive routing.

| Split | Base counts ; interaction | Instruct counts ; interaction |
|---|---:|---:|
| cross_perp_gate | 0/0/150 ; -7.021 ; +0.000 | 1/0/149 ; -7.787 ; -0.003 |
| cross_par_gate | 8/0/139 ; -3.407 ; +0.005 | 21/0/127 ; -3.140 ; +0.007 |

## T2/T3 · Local off-diagonal transport

The directional derivative at the clean h23 state is approximated by centered differences, (F(h + εv) − F(h − εv))/(2ε), with native prefix KV fixed. It is not an exact autodifferentiated Jacobian. The raw residual output is projected into the original 30-row unembedding span; the readout below is after the actual final RMS normalization. A positive target-minus-original-word readout agrees in sign with constructive transport, but the local derivative is not a decomposition of the finite full edit.

| Model | ε | Parallel word readout | Perpendicular word readout | Perpendicular raw-output energy in span |
|---|---:|---:|---:|---:|
| B | 0.01 | +1.2939 | +0.4264 | 2.277% |
| B | 0.005 | +1.2939 | +0.4264 | 2.277% |
| I | 0.01 | +1.6108 | +0.5124 | 2.122% |
| I | 0.005 | +1.6108 | +0.5124 | 2.123% |

The two step sizes provide a numerical stability check, not a proof of exact derivative accuracy. The JSON also records digit readouts and post-normalization projected fractions. Since both readout directions lie in the answer-row span, this readout receives only the corresponding projected part of the normalized derivative.

## T2/T3 · Interaction dimension

SVD rows are uncentered swap-by-feature matrices. Interaction residual is full − parallel − perpendicular + clean; the product matrix uses the elementwise SwiGLU gate × value at the indicated layer. Numerical rank counts singular values above 10⁻⁹ of the maximum; inputs arise from FP32 forwards, so the reported rank is tolerance-dependent and small singular values can reflect numerical noise. Effective rank is exp(entropy of squared-singular-value shares). The first and first-three energy shares are sums of squared singular values, not causal shares.

| Model | Matrix | Rank | Effective rank | Top 1 | Top 3 |
|---|---|---:|---:|---:|---:|
| B | MLP26 residual | 150 | 15.125 | 25.03% | 49.39% |
| B | MLP26 gate × value | 150 | 11.166 | 33.81% | 60.94% |
| I | MLP26 residual | 150 | 17.112 | 22.33% | 48.56% |
| I | MLP26 gate × value | 150 | 13.880 | 30.01% | 55.09% |

## T4 · False-bedrock certificate ledger

| Hypothesis | T1 identity/baseline | T2 metric/variation | T3 intervention | T4 verdict |
|---|---|---|---|---|
| H1: two simultaneous directions are necessary to obtain the aggregate win counts at matched total norm | W14 replay, 150 swaps/model | Same per-swap full norm | Parallel-only yields 70/93 versus 30/48 full | FALSE_BEDROCK_SUSPECT |
| H1: norm alone fully explains which swaps win | Same swaps and norm | Perpendicular and random controls; overlap sets | Matched perpendicular has 0/0 wins; four full-only wins per model | FALSE_BEDROCK_SUSPECT |
| H2: MLP26 plays a substantial causal role in this finite interaction | Exact W14 four trajectories | Lens and per-layer freezes | MLP26 freeze removes a majority of word-margin interaction in both | CERTIFIED_BEDROCK, scoped to this intervention |
| H2: a unique natural gate × value or attention × MLP circuit explains the effect | Fixed native prefix; split trajectories are synthetic | Gate, value, attention and product tests | Freezes and splits alter downstream trajectories and are not unique mediation | OPEN_BOUNDARY |
| H3: perpendicular perturbation has constructive local downstream word readout | Same span and clean h23 | Two centered-difference step sizes | Signed response and output projection are positive in both | SUPPORTED, numerical approximation; exact Jacobian OPEN_BOUNDARY |
| H4: the measured qualitative pattern holds for B and I | Two pinned checkpoints, same swaps | Counts, traces and all freezes | Both show matched-parallel wins and strong MLP26 dependence | CERTIFIED_BEDROCK for these checkpoints; general invariance OPEN_BOUNDARY |

## Reproducibility and limitations

The result SHA-256 is `017245b214d61e5a5a3767b9721b9b405253d564f378657177239b2708794f19` in all three independently guarded CPU runs: `-I -B`, `-I -O -B`, and `-I -B -W error`. The three snapshots are in `w16a_work/`. The script uses deterministic PyTorch algorithms, fixed seeds, six PyTorch threads, one interop thread, MKL COMPATIBLE branch with dynamic threading disabled, offline local pinned checkpoints and FP32 model forwards; geometry/SVD and summary reductions use FP64 where shown. The script checks its own AST for bare asserts and verifies W14-A source and checkpoint hashes. Each run used the 12-GiB host guard with the 420-second timeout and no GPU-idle check.

This study does not supply an exact autodifferentiated Jacobian, independent prompt sampling, a distribution of random controls, or a unique mediation decomposition. SVD numerical rank is not an exact algebraic rank. Per-layer lens increments and knockouts cannot be summed as independent causal contributions. The comparisons support specific observed behavior, not a general claim about arithmetic, all prompts, or all Qwen checkpoints.
