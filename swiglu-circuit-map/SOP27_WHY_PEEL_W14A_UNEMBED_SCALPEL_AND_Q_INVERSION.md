# W14-A · Peel 7 · What changes the answer, and why did Q improve?

[LPI-210 · Peel 6](SOP27_WHY_PEEL_W13A_CHANGED_CODE_AND_PREFIX_Q.md) · [Probe](scripts/probe_w14a_unembed_scalpel_and_q_inversion.py) · [Results](w14a_results.json) · [Receipt](RECEIPT_W14A.md)

**The digit-to-spoken subtraction result needs both components at the tested gain.** The full h23 digit contrast steers B and I to the target word on 30 and 48 of 150 trials. Each component alone scores zero. The combined margin shift exceeds the sum of the isolated shifts by 2.818 and 3.988 logits. In reverse, even a contrast orthogonal to both the raw and gain-weighted answer rows can steer a few digit outputs. This rules out a single explanation based on the amount of energy along the unembedding.

**The corrupted readout is already repairable before MLP23.** With prefix deletion still active, replacing y23 reproduces every native ADD prediction, errors included. Restoring six h23 coordinates recovers 5 of 13 and 4 of 9 losses. Layers 0–11 contribute most of the loss in the three-band experiment.

**The same edit weakens B/I subtraction and strengthens Q subtraction.** B and I lose confidence on 31/32 each. B’s narrowest surviving margin is 0.00504. Q’s seven corrections all displace the same token, `1`. Removing the value contribution on opposition sites recovers the exact seven. Removing opposition at just the two operands instead drops Q to 17/32. The operator and the first sixteen layers deserve particular attention.

All pairs are B then I. These are finite interventions on three specific checkpoints. The [T4 ledger](#t4--certificate-ledger) separates observed effects from mechanisms that remain unresolved.

## T1 · What is fixed?

The [probe](scripts/probe_w14a_unembed_scalpel_and_q_inversion.py) imports the [W13-A decoder](scripts/probe_w13a_changed_code_and_prefix_q.py) after verifying both its source and [results](w13a_results.json). All three pinned Qwen2.5 snapshots use the embedding tensor as the output head, with tied embeddings enabled, no separate serialized head and zero alias difference. Model paths and config, weight, tokenizer and tokenizer-config hashes are in `models.*`. B and I are the 1.5B base and instruction models (28 layers, width 1536). Q is the 0.5B base model (24 layers, width 896). Layers start at zero. No chat template, sampling or answer restriction is applied.

We use all 36 positive ordered additions up to 9. Of 35 positive subtractions with minuend 3–9, remove 4−2, 6−3 and 8−4, leaving 32 disjoint SUB. We retain all 71 rows for replay. Reported SUB statistics use only the 32. For a centered readout matrix X, categorical operand design D and joint design J adding answer indicators, U = ‖(P_J − P_D)X‖²_F / ‖X‖²_F, using Moore–Penrose projectors. The additive and joint ranks are 15 and 21 for ADD, 14 and 20 for SUB. U describes a panel, never a single prompt. No seven-row U is inferred.

### Two output formats at the same boundary

D and W denote the original digit and spoken prompts. D ends in a space after the equals sign. W has the two W13-A spoken demonstrations and ends at `equals`. In AD, AW, BD and BW, the first letter specifies the template and the last specifies the output. Examples below show the complete prefix through the opening quote. Each bracket contains two synchronized alternatives. Brackets and bars are omitted in actual prompts.

```text
10 + 10 = 20 (twenty)
20 - 10 = 10 (ten)
Write the answer as a single [digit|English word].
6 - 2
[Digit|Word]: "
```

```text
Digit: 10 + 10 = "20"
Word: 10 + 10 = "twenty"
Digit: 20 - 10 = "10"
Word: 20 - 10 = "ten"
Return the result using [one numeral|one English word].
[Digit|Word]: 6 - 2 = "
```

All operands, operator, examples, punctuation and answer boundary are fixed within each pair. Only the instruction and its matching format label change. The English request adds one token, shifting the absolute readout position by one. Both templates are new to W13-A and were screened on native accuracy before interventions. In the plain instruction pilot ending in `6 - 2 =` with the analogous operands, both models gave a space on all 68 word trials, scoring 0/36 and 0/32. The same bare instruction with an opening quote gave I only 1/36 and 0/32 on digits and 27/36 and 0/32 on words. We therefore used the shared examples above. The [plain pilot](w14a_r4/pilot.log) and [shared-example pilot](w14a_r4/pilot3.log) record native accuracy on this panel. The retained templates correspond to pilot 3 modes 3 and 2 respectively. These are held out from Peel 6, with no independent test of template selection or training on one template to predict the other.

| Model | Boundary | Tokens | Final ID | ADD /36 | SUB /32 |
| --- | ---: | ---: | ---: | ---: | ---: |
| B | D | 6 | 220 | 34 | 32 |
| B | W | 16 | 16819 | 36 | 32 |
| B | AD | 42 | 330 | 35 | 32 |
| B | AW | 43 | 330 | 36 | 31 |
| B | BD | 70 | 330 | 36 | 32 |
| B | BW | 71 | 330 | 36 | 31 |
| I | D | 6 | 220 | 35 | 32 |
| I | W | 16 | 16819 | 36 | 32 |
| I | AD | 42 | 330 | 36 | 32 |
| I | AW | 43 | 330 | 35 | 29 |
| I | BD | 70 | 330 | 36 | 32 |
| I | BW | 71 | 330 | 35 | 29 |

### Which unembedding rows?

All three tokenizers have the same audited rows. In 0–9 order, bare digits are 15–24 and spaced digits are **two tokens**, 220 then 15–24. Token 220 encodes whitespace alone. It is excluded. Bare words are 14154, 603, 19789, 27856, 34024, 52670, 50364, 80185, 67532, 93223. Spaced words are 7168, 825, 1378, 2326, 3040, 4236, 4743, 8094, 8063, 11627. The tokenizer check concatenates each complete prompt with each possible continuation. Scoring uses spaced words for W and bare words for AW/BW.

For a donor panel, remove categorical operand effects and average the residuals by correct answer. The patch is the target centroid minus the source centroid at h23, **the post-MLP residual**, which also contains the incoming y23. This design cannot assign the entire vector to MLP23 alone. All W13-style donor panels use ADD. Fixed-format tests use the same operator on both sides and pair every operand realization in the two formats. Donors and recipients can share examples. This tests an intervention on a known set, with no out-of-sample claim.

For rows R, reduced QR of Rᵀ gives Q and the projector QQᵀ. Digit and word have ranks 10 and 20. Their union has rank 30. The two individual subspaces are nonorthogonal. The digit and word energy shares therefore need not sum to the union share. **Both** means the union projection, **perp** its complement. For the final RMSNorm gain γ, the row acting on the residual before scalar normalization is γ ⊙ Rᵢ. **Strict** removes the combined span of raw and gain-weighted rows (rank 60). It leaves answer-logit numerators unchanged at a direct exit in exact arithmetic. RMS rescaling can still change margins, and untested vocabulary rows remain free to move. At any earlier cut the remaining blocks can create new projections.

Every donor is split in FP64 and injected into an FP32 forward. The control is a seeded isotropic Gaussian projected off all 60 directions and the remaining strict contrast, then scaled to the **full** contrast norm. It is matched to the full intervention, with no renormalization of components. One direction per trial is reused across gains and cuts. The wrong-target control reassigns the response to another target from the same prompt. Neither control provides independent samples of model training.

## T2 · E1 energy and E3 continuous outcomes

### E1 · Where does the contrast lie?

Entries are Σ‖PΔ‖² / Σ‖Δ‖² over the indicated ordered swap panel. The JSON gives the full precision fractions, individual squared norms and per-trial fractions in `models.*.E1.tests.*.energy`. The corresponding indices are in `swaps` or `fixed_swaps` in owner, source, target, wrong-target row order.

| Model | Donor → recipient | Digit | Word | Both | Perp | Strict |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| B | AD ADD → AW ADD | 0.256669887 | 0.224826279 | 0.268800461 | 0.731199539 | 0.716023564 |
| B | AD SUB → AW SUB | 0.241548369 | 0.202391421 | 0.253144704 | 0.746855296 | 0.733884912 |
| B | AW ADD → AD ADD | 0.262356455 | 0.232718787 | 0.279153860 | 0.720846140 | 0.703673487 |
| B | AW SUB → AD SUB | 0.236627003 | 0.203002196 | 0.252045581 | 0.747954419 | 0.733261399 |
| B | BD ADD → BW ADD | 0.269576386 | 0.236760147 | 0.285070643 | 0.714929357 | 0.700223417 |
| B | BD SUB → BW SUB | 0.265248957 | 0.220827366 | 0.275707333 | 0.724292667 | 0.710493524 |
| B | BW ADD → BD ADD | 0.266115368 | 0.234071070 | 0.284508763 | 0.715491237 | 0.699550008 |
| B | BW SUB → BD SUB | 0.252167027 | 0.214983847 | 0.266438587 | 0.733561413 | 0.717632941 |
| B | D ADD → D SUB | 0.242984647 | 0.202098341 | 0.260033157 | 0.739966843 | 0.724337823 |
| B | D ADD → W ADD | 0.243099359 | 0.202898413 | 0.257528935 | 0.742471065 | 0.725943282 |
| B | D ADD → W SUB | 0.242984647 | 0.202098341 | 0.260033157 | 0.739966843 | 0.724337823 |
| B | W ADD → D SUB | 0.255251750 | 0.218987634 | 0.269269323 | 0.730730677 | 0.715854813 |
| I | AD ADD → AW ADD | 0.248574286 | 0.218693173 | 0.260965137 | 0.739034863 | 0.723598501 |
| I | AD SUB → AW SUB | 0.241162455 | 0.201527990 | 0.252811732 | 0.747188268 | 0.733526524 |
| I | AW ADD → AD ADD | 0.247912111 | 0.217017780 | 0.262126670 | 0.737873330 | 0.720437797 |
| I | AW SUB → AD SUB | 0.243926341 | 0.208664292 | 0.256050144 | 0.743949856 | 0.729572745 |
| I | BD ADD → BW ADD | 0.247679899 | 0.216477457 | 0.262933260 | 0.737066740 | 0.721911810 |
| I | BD SUB → BW SUB | 0.255035690 | 0.212846251 | 0.265667353 | 0.734332647 | 0.720811346 |
| I | BW ADD → BD ADD | 0.244969608 | 0.213827936 | 0.263484422 | 0.736515578 | 0.720436456 |
| I | BW SUB → BD SUB | 0.249335555 | 0.212905418 | 0.263577985 | 0.736422015 | 0.721767715 |
| I | D ADD → D SUB | 0.240270712 | 0.201985869 | 0.256722085 | 0.743277915 | 0.727778572 |
| I | D ADD → W ADD | 0.241095696 | 0.202545203 | 0.255016177 | 0.744983823 | 0.728711115 |
| I | D ADD → W SUB | 0.240270712 | 0.201985869 | 0.256722085 | 0.743277915 | 0.727778572 |
| I | W ADD → D SUB | 0.253366246 | 0.218401541 | 0.267643658 | 0.732356342 | 0.717275855 |

### E3 · Does 32/32 conceal the same loss?

Write x for the incoming residual, a for the attention update, y = x + a and h = y + MLP(y). Define g = ⟨MLP(y) − MLP(x), a⟩ / ‖a‖² and q = min(g, 0) a. In each selected layer, subtract q from h at positions 0–3, namely the first operand, operator, intervening space and second operand. The equals token and final space remain live. All edited trajectories recompute g and propagate their own states and attention. Δ means intervention minus native. Log P is the natural log probability of the true token. Margin is its logit minus the largest **other** logit over the full vocabulary. Each minimum is over prompts. U is taken at h23 for B/I and h20 for Q.

| Model | Panel | Accuracy | Mean log P | Δ log P | Mean margin | Δ margin | Min margin | U | Δ U |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B | ADD | 34 → 21 | -0.85821 → -1.30466 | -0.44645 | 0.79233 → 0.11428 | -0.67805 | -0.61652 → -1.18124 | 0.29478 → 0.25290 | -0.04188 |
| B | SUB | 32 → 32 | -0.60583 → -0.77463 | -0.16880 | 1.48993 → 1.21075 | -0.27918 | 0.77923 → 0.00504 | 0.35649 → 0.32804 | -0.02845 |
| I | ADD | 35 → 26 | -0.67821 → -1.12209 | -0.44389 | 1.13450 → 0.34839 | -0.78612 | -0.35999 → -1.01571 | 0.31278 → 0.26330 | -0.04948 |
| I | SUB | 32 → 32 | -0.43376 → -0.57710 | -0.14333 | 1.93940 → 1.61578 | -0.32362 | 1.11751 → 0.40219 | 0.38125 → 0.35742 | -0.02383 |
| Q | ADD | 19 → 14 | -1.42308 → -1.52104 | -0.09797 | 0.05977 → -0.13391 | -0.19368 | -1.72526 → -1.49929 | 0.13017 → 0.13559 | +0.00541 |
| Q | SUB | 20 → 27 | -1.44814 → -1.14562 | +0.30252 | 0.21844 → 0.57636 | +0.35792 | -1.18942 → -0.73310 | 0.05777 → 0.12918 | +0.07141 |

**Both effects are present.** SUB starts with a larger mean and minimum margin. It also loses only 37.8% and 32.3% as much mean log probability as ADD. The U drops are 67.9% and 48.2% of the ADD drops, so a stable argmax hides a measurable geometric change. Log P decreases on 31/32 SUB prompts in each model, versus 36/36 and 35/36 ADD. The two smallest surviving SUB margins after deletion occur on B’s 8−1 and I’s 9−1. Even excluding true answer 1, SUB Δ log P is −0.16297 and −0.13500 on the remaining 25. These descriptive comparisons do not match the operators for operand distribution or difficulty.

For context, the [W13-A eight matched controls](w13a_results.json) under `E4.scopes.prefix_only.panels.SUB_DISJOINT_MULTI` all retained 32/32 in B and I. Their Δ log P ranges are [−0.14720, +0.00640] and [−0.06786, −0.00319]. Deletion falls below every control. Q’s controls give 13–17 correct and Δ log P in [−0.24279, −0.04837]. The observed +0.30252 exceeds every one. These controls come from the prior run of the identical deletion.

## T3 · E1 causal tests

### Same h23 vector, three insertion points

For every source realization with answer 2 through 8, try all six other answers in that range. The 25 SUB and 28 ADD realizations yield 150 and 168 trials. These repeated edits share prompts. They are not independent binomial observations. Each cell gives **target wins in the recipient format (mean shift in target-minus-source logit)**. All these recipients start correct on the eligible rows. Donors stay fixed at h23 even in late tests.

The readout intervention has no influence on earlier tokens. We reuse their keys and values while recomputing the readout and its own key and value after the cut. The final MLP is **still live at y27**. At h27, only RMSNorm and the head remain. This extra exit comparison checks the direct-write interpretation.

#### h23

| Model | Path | N | full | both | perp | digit | word | strict | control |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B | D ADD → D SUB | 150 | 63 (+2.698) | 25 (+1.777) | 0 (+0.441) | 24 (+1.745) | 7 (+1.246) | 0 (+0.399) | 0 (+0.046) |
| B | D ADD → W ADD | 168 | 52 (+6.929) | 0 (+2.890) | 0 (+1.167) | 0 (+2.679) | 0 (+2.333) | 0 (+1.060) | 0 (+0.129) |
| B | D ADD → W SUB | 150 | 30 (+6.421) | 0 (+2.688) | 0 (+0.915) | 0 (+2.432) | 0 (+2.140) | 0 (+0.830) | 0 (+0.090) |
| B | W ADD → D SUB | 150 | 111 (+3.963) | 79 (+3.102) | 6 (+0.871) | 81 (+3.079) | 62 (+2.412) | 4 (+0.814) | 0 (+0.078) |
| I | D ADD → D SUB | 150 | 59 (+2.974) | 20 (+1.842) | 0 (+0.451) | 16 (+1.808) | 2 (+1.276) | 0 (+0.405) | 0 (+0.039) |
| I | D ADD → W ADD | 168 | 68 (+9.646) | 5 (+3.983) | 0 (+1.490) | 3 (+3.699) | 0 (+3.150) | 0 (+1.333) | 0 (+0.105) |
| I | D ADD → W SUB | 150 | 48 (+8.762) | 0 (+3.527) | 0 (+1.247) | 0 (+3.204) | 0 (+2.794) | 0 (+1.124) | 0 (+0.091) |
| I | W ADD → D SUB | 150 | 104 (+4.305) | 68 (+3.091) | 4 (+0.863) | 69 (+3.054) | 41 (+2.326) | 1 (+0.811) | 0 (+0.058) |

#### y27

| Model | Path | N | full | both | perp | digit | word | strict | control |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B | D ADD → D SUB | 150 | 24 (+1.988) | 20 (+1.901) | 0 (+0.070) | 20 (+1.879) | 4 (+1.371) | 0 (+0.040) | 0 (-0.046) |
| B | D ADD → W ADD | 168 | 0 (+2.791) | 0 (+2.638) | 0 (+0.196) | 0 (+2.456) | 0 (+2.579) | 0 (+0.157) | 0 (+0.019) |
| B | D ADD → W SUB | 150 | 0 (+2.881) | 0 (+2.719) | 0 (+0.189) | 0 (+2.446) | 0 (+2.609) | 0 (+0.168) | 0 (-0.034) |
| B | W ADD → D SUB | 150 | 99 (+3.085) | 85 (+2.943) | 0 (+0.064) | 82 (+2.916) | 50 (+2.252) | 0 (+0.029) | 0 (-0.093) |
| I | D ADD → D SUB | 150 | 23 (+2.327) | 18 (+2.223) | 0 (+0.084) | 18 (+2.199) | 2 (+1.619) | 0 (+0.050) | 0 (-0.042) |
| I | D ADD → W ADD | 168 | 0 (+4.021) | 0 (+3.808) | 0 (+0.250) | 0 (+3.559) | 0 (+3.640) | 0 (+0.202) | 0 (+0.060) |
| I | D ADD → W SUB | 150 | 0 (+3.973) | 0 (+3.732) | 0 (+0.276) | 0 (+3.365) | 0 (+3.536) | 0 (+0.246) | 0 (+0.012) |
| I | W ADD → D SUB | 150 | 84 (+3.333) | 74 (+3.194) | 0 (+0.073) | 71 (+3.165) | 39 (+2.469) | 0 (+0.042) | 0 (-0.080) |

#### h27

| Model | Path | N | full | both | perp | strict |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| B | D ADD → D SUB | 150 | 101 (+3.644) | 102 (+3.599) | 0 (+0.052) | 0 (+0.003) |
| B | D ADD → W ADD | 168 | 0 (+4.104) | 0 (+4.070) | 0 (+0.029) | 0 (-0.004) |
| B | D ADD → W SUB | 150 | 0 (+4.719) | 0 (+4.677) | 0 (+0.046) | 0 (+0.000) |
| B | W ADD → D SUB | 150 | 125 (+5.445) | 125 (+5.418) | 0 (+0.055) | 0 (+0.013) |
| I | D ADD → D SUB | 150 | 103 (+4.006) | 103 (+3.958) | 0 (+0.055) | 0 (+0.004) |
| I | D ADD → W ADD | 168 | 2 (+5.296) | 2 (+5.251) | 0 (+0.042) | 0 (-0.001) |
| I | D ADD → W SUB | 150 | 1 (+5.929) | 1 (+5.872) | 0 (+0.067) | 0 (+0.011) |
| I | W ADD → D SUB | 150 | 121 (+5.543) | 120 (+5.530) | 0 (+0.039) | 0 (+0.015) |

The digit ADD contrast used on SUB has **26.0033% / 25.6722%** of its pooled energy in the union and **20.2098% / 20.1986%** in the word span alone. The latter may reflect correlated output rows. It does not establish that MLP23 explicitly computes a word bias.

- On digit SUB the union alone steers 25/20 and the complement steers 0/0. The full contrast steers 63/59. Even the word projection has 7/2 digit wins. On spoken SUB the union alone provides a larger margin shift than the complement, yet **neither** reaches the target once. Both contribute at the tested amplitude. The full effect disappears at y27 and falls to 0/1 at h27. The full h23 wrong-target control scores 1/1, and no full h23 trial selects the opposite-format target.
- For spoken SUB, the mean finite interaction is L(full) − L(both) − L(perp), where L is the change in target-minus-source logit. The +2.81816 / +3.98795 excess is already present in a continuous metric. A top-1 threshold alone cannot explain it. It includes all nonlinearities after the cut, including normalization. This comparison isolates neither an individual layer nor a specific type of computation.
- For **W ADD → D SUB** the raw complement steers 6/4 at h23. The strict complement still steers 4/1, versus 1/0 wrong-target, 0/0 equal-energy random and 0/0 strict at either late cut. These are sparse examples of downstream conversion into answer preference. They cannot certify a universal magnitude code. The direct-exit strict changes in mean logit difference are small but need not vanish because of scalar RMS normalization.

The four B strict wins in reverse are 6−2 → 5, 7−2 → 6, 8−3 → 4 and 9−4 → 4. I shares just 9−4 → 4. All are adjacent-value changes. Strict reverse patches change the native top token 20 times in B and four times in I, so 16 and three changes miss the requested target. No strict late patch changes any top token across these four paths. The table below compares **the same trials** at h23. “Positive” counts positive finite logit interactions. “Full only” counts full wins where both isolated patches miss. “Both without full” and “Perp without full” count the converse for each component. “Full wrong” uses the reassigned full patch.

| Model | Path | N | Mean interaction | Positive | Full only | Both without full | Perp without full | Full wrong |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B | D ADD → D SUB | 150 | +0.48013 | 143 | 39 | 1 | 0 | 0 |
| B | D ADD → W ADD | 168 | +2.87240 | 167 | 52 | 0 | 0 | 2 |
| B | D ADD → W SUB | 150 | +2.81816 | 149 | 30 | 0 | 0 | 1 |
| B | W ADD → D SUB | 150 | -0.01006 | 76 | 34 | 2 | 0 | 0 |
| I | D ADD → D SUB | 150 | +0.68065 | 148 | 39 | 0 | 0 | 1 |
| I | D ADD → W ADD | 168 | +4.17274 | 168 | 63 | 0 | 0 | 3 |
| I | D ADD → W SUB | 150 | +3.98795 | 150 | 48 | 0 | 0 | 1 |
| I | W ADD → D SUB | 150 | +0.35072 | 102 | 39 | 3 | 0 | 1 |

### Fixed operands and operator

Within each template the digit and word runs use the identical arithmetic panel. The readout and projection procedure is the same for both directions. For each eligible prompt use the two targets at cyclic offsets +2 and −2 over 2–8, giving 56 ADD and 50 SUB trials. Each of α = 0.5, 1, 1.5, 2 multiplies the component as extracted. No threshold or gain was chosen from the observed flips.

Cells show **target wins from initially correct recipients (mean logit shift over all trials)**. The denominator for the wins is “Eligible”. The other-format and wrong-target columns give counts over N in full / both / perp / control order. Other-format counts require the target value in the opposite format. Wrong-target counts score the intended target after applying the other patch on the same recipient. Full raw top IDs, all-trial target counts, actual changes and margins are in the JSON.

The table below pools both templates and both operators for each model and direction, 212 trials each. Component columns count wins from initially correct recipients. “Full other” and “Full wrong” use all 212 trials. The last two columns restrict further to prompts where **both** formats were initially correct and show the number of such trials and their full-patch wins.

| Model | Direction | α | Eligible | Full | Both | Perp | Control | Full other | Full wrong | Both native | Full if both native |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B | D → W | 0.5 | 210 | 61 | 9 | 2 | 0 | 0 | 0 | 208 | 61 |
| B | D → W | 1.0 | 210 | 155 | 96 | 17 | 0 | 0 | 1 | 208 | 154 |
| B | D → W | 1.5 | 210 | 160 | 138 | 55 | 0 | 2 | 1 | 208 | 158 |
| B | D → W | 2.0 | 210 | 154 | 155 | 71 | 1 | 4 | 1 | 208 | 152 |
| B | W → D | 0.5 | 210 | 1 | 0 | 0 | 0 | 0 | 0 | 208 | 1 |
| B | W → D | 1.0 | 210 | 106 | 28 | 0 | 0 | 0 | 1 | 208 | 104 |
| B | W → D | 1.5 | 210 | 145 | 93 | 9 | 0 | 0 | 1 | 208 | 143 |
| B | W → D | 2.0 | 210 | 159 | 135 | 21 | 0 | 0 | 1 | 208 | 157 |
| I | D → W | 0.5 | 204 | 32 | 8 | 3 | 0 | 1 | 1 | 204 | 32 |
| I | D → W | 1.0 | 204 | 137 | 76 | 11 | 0 | 5 | 1 | 204 | 137 |
| I | D → W | 1.5 | 204 | 148 | 121 | 40 | 0 | 7 | 0 | 204 | 148 |
| I | D → W | 2.0 | 204 | 145 | 145 | 53 | 1 | 11 | 0 | 204 | 145 |
| I | W → D | 0.5 | 212 | 2 | 0 | 0 | 0 | 0 | 0 | 204 | 2 |
| I | W → D | 1.0 | 212 | 113 | 35 | 1 | 0 | 0 | 0 | 204 | 108 |
| I | W → D | 1.5 | 212 | 158 | 106 | 13 | 0 | 0 | 0 | 204 | 153 |
| I | W → D | 2.0 | 212 | 166 | 149 | 33 | 0 | 0 | 0 | 204 | 161 |

At unit gain, steering survives identical operand spelling in both directions and both templates. With both native answers correct, B gets 154/208 D → W and 104/208 W → D. I gets 137/204 and 108/204. The unit-gain random control scores zero in all four pools. The union usually carries more steering than its complement at α = 1. At α = 2 even the complement steers 71/210 and 53/204 D → W, versus 1/210 and 1/204 random. The fixed sweep uses the raw complement, so its successes cannot all be attributed to downstream conversion without a gain-weighted test.

Format preservation has exceptions. I gives five opposite-format target tokens among the 212 D → W trials at α = 1 and eleven at α = 2. An opposite-format token on a natively wrong trial need not be a newly induced error. Effects also depend on context. At α = 1 the W → D SUB full patch in B succeeds on 9/50 for template A and 35/50 for template B. These tests remove operand spelling as a necessary cause of cross-format steering. They leave instruction token count and the choice of demonstrations as possible modulators.

<details>
<summary>All 64 fixed-format conditions by template and operator</summary>

#### Model B

| Path | Eligible / N | α | Full | Both | Perp | Control | Other format | Wrong target |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| AD ADD → AW ADD | 56 / 56 | 0.5 | 18 (+4.080) | 1 (+2.301) | 0 (+0.928) | 0 (+0.031) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| AD ADD → AW ADD | 56 / 56 | 1.0 | 38 (+8.499) | 29 (+5.976) | 1 (+2.387) | 0 (+0.146) | 0 / 0 / 0 / 0 | 0 / 1 / 0 / 0 |
| AD ADD → AW ADD | 56 / 56 | 1.5 | 40 (+9.761) | 37 (+8.851) | 12 (+3.808) | 0 (+0.369) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| AD ADD → AW ADD | 56 / 56 | 2.0 | 39 (+10.069) | 38 (+10.189) | 19 (+4.681) | 0 (+0.692) | 0 / 0 / 0 / 0 | 0 / 0 / 1 / 0 |
| AD SUB → AW SUB | 50 / 50 | 0.5 | 28 (+5.627) | 7 (+2.922) | 2 (+1.694) | 0 (+0.040) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| AD SUB → AW SUB | 50 / 50 | 1.0 | 39 (+9.941) | 29 (+6.731) | 13 (+4.128) | 0 (+0.186) | 0 / 0 / 0 / 0 | 0 / 0 / 1 / 0 |
| AD SUB → AW SUB | 50 / 50 | 1.5 | 39 (+10.609) | 41 (+9.217) | 22 (+5.659) | 0 (+0.489) | 0 / 0 / 0 / 0 | 0 / 1 / 1 / 0 |
| AD SUB → AW SUB | 50 / 50 | 2.0 | 36 (+10.654) | 41 (+10.205) | 21 (+6.148) | 1 (+0.915) | 0 / 0 / 0 / 0 | 0 / 1 / 3 / 1 |
| AW ADD → AD ADD | 54 / 56 | 0.5 | 0 (+1.777) | 0 (+1.136) | 0 (+0.330) | 0 (-0.020) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| AW ADD → AD ADD | 54 / 56 | 1.0 | 25 (+5.339) | 7 (+2.980) | 0 (+0.909) | 0 (-0.015) | 0 / 0 / 0 / 0 | 1 / 0 / 0 / 0 |
| AW ADD → AD ADD | 54 / 56 | 1.5 | 36 (+8.649) | 21 (+5.487) | 0 (+1.731) | 0 (+0.027) | 0 / 0 / 0 / 0 | 1 / 0 / 0 / 0 |
| AW ADD → AD ADD | 54 / 56 | 2.0 | 41 (+10.158) | 35 (+7.913) | 3 (+2.629) | 0 (+0.109) | 0 / 0 / 0 / 0 | 1 / 1 / 0 / 0 |
| AW SUB → AD SUB | 50 / 50 | 0.5 | 0 (+1.067) | 0 (+0.737) | 0 (+0.145) | 0 (-0.003) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| AW SUB → AD SUB | 50 / 50 | 1.0 | 9 (+3.438) | 1 (+1.817) | 0 (+0.525) | 0 (-0.006) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| AW SUB → AD SUB | 50 / 50 | 1.5 | 27 (+6.671) | 8 (+3.359) | 2 (+1.185) | 0 (-0.001) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| AW SUB → AD SUB | 50 / 50 | 2.0 | 35 (+8.989) | 16 (+5.221) | 3 (+1.996) | 0 (+0.019) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BD ADD → BW ADD | 56 / 56 | 0.5 | 11 (+4.411) | 1 (+2.337) | 0 (+0.896) | 0 (+0.040) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BD ADD → BW ADD | 56 / 56 | 1.0 | 42 (+11.298) | 28 (+6.888) | 3 (+2.675) | 0 (+0.209) | 0 / 0 / 0 / 0 | 1 / 0 / 0 / 0 |
| BD ADD → BW ADD | 56 / 56 | 1.5 | 45 (+13.578) | 40 (+11.147) | 9 (+4.931) | 0 (+0.477) | 1 / 0 / 0 / 0 | 0 / 0 / 1 / 0 |
| BD ADD → BW ADD | 56 / 56 | 2.0 | 42 (+14.227) | 45 (+13.400) | 16 (+6.559) | 0 (+0.802) | 3 / 0 / 0 / 0 | 0 / 0 / 1 / 0 |
| BD SUB → BW SUB | 48 / 50 | 0.5 | 4 (+3.477) | 0 (+1.640) | 0 (+0.597) | 0 (+0.019) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BD SUB → BW SUB | 48 / 50 | 1.0 | 36 (+11.202) | 10 (+5.344) | 0 (+2.395) | 0 (+0.081) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BD SUB → BW SUB | 48 / 50 | 1.5 | 36 (+14.188) | 20 (+9.755) | 12 (+5.133) | 0 (+0.193) | 1 / 2 / 0 / 0 | 1 / 1 / 0 / 0 |
| BD SUB → BW SUB | 48 / 50 | 2.0 | 37 (+14.814) | 31 (+12.758) | 15 (+6.953) | 0 (+0.376) | 1 / 4 / 0 / 0 | 1 / 1 / 0 / 0 |
| BW ADD → BD ADD | 56 / 56 | 0.5 | 0 (+2.441) | 0 (+1.426) | 0 (+0.357) | 0 (+0.040) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BW ADD → BD ADD | 56 / 56 | 1.0 | 37 (+8.576) | 8 (+4.366) | 0 (+1.169) | 0 (+0.122) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BW ADD → BD ADD | 56 / 56 | 1.5 | 47 (+12.267) | 37 (+8.635) | 0 (+2.595) | 0 (+0.257) | 0 / 0 / 0 / 0 | 0 / 0 / 1 / 0 |
| BW ADD → BD ADD | 56 / 56 | 2.0 | 47 (+13.393) | 46 (+11.883) | 6 (+4.132) | 0 (+0.440) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BW SUB → BD SUB | 50 / 50 | 0.5 | 1 (+2.621) | 0 (+1.478) | 0 (+0.159) | 0 (-0.023) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BW SUB → BD SUB | 50 / 50 | 1.0 | 35 (+9.590) | 12 (+4.776) | 0 (+1.314) | 0 (-0.042) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BW SUB → BD SUB | 50 / 50 | 1.5 | 35 (+12.278) | 27 (+8.993) | 7 (+3.194) | 0 (-0.004) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BW SUB → BD SUB | 50 / 50 | 2.0 | 36 (+12.883) | 38 (+11.990) | 9 (+4.362) | 0 (+0.118) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |

#### Model I

| Path | Eligible / N | α | Full | Both | Perp | Control | Other format | Wrong target |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| AD ADD → AW ADD | 56 / 56 | 0.5 | 15 (+7.736) | 4 (+3.902) | 0 (+1.665) | 0 (+0.006) | 1 / 0 / 0 / 0 | 1 / 0 / 0 / 0 |
| AD ADD → AW ADD | 56 / 56 | 1.0 | 38 (+15.798) | 31 (+11.033) | 4 (+4.770) | 0 (+0.442) | 1 / 0 / 1 / 0 | 0 / 0 / 0 / 0 |
| AD ADD → AW ADD | 56 / 56 | 1.5 | 38 (+17.201) | 39 (+16.038) | 11 (+7.459) | 0 (+1.326) | 2 / 1 / 1 / 0 | 0 / 0 / 0 / 0 |
| AD ADD → AW ADD | 56 / 56 | 2.0 | 37 (+17.462) | 41 (+18.114) | 16 (+8.537) | 1 (+2.437) | 2 / 1 / 1 / 0 | 0 / 0 / 0 / 0 |
| AD SUB → AW SUB | 50 / 50 | 0.5 | 10 (+7.681) | 3 (+3.581) | 3 (+2.087) | 0 (+0.103) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| AD SUB → AW SUB | 50 / 50 | 1.0 | 34 (+18.046) | 18 (+10.217) | 4 (+5.856) | 0 (+0.569) | 0 / 0 / 0 / 0 | 0 / 1 / 1 / 0 |
| AD SUB → AW SUB | 50 / 50 | 1.5 | 37 (+20.928) | 29 (+16.222) | 13 (+9.258) | 0 (+1.402) | 0 / 0 / 0 / 0 | 0 / 2 / 1 / 1 |
| AD SUB → AW SUB | 50 / 50 | 2.0 | 36 (+20.978) | 38 (+19.775) | 13 (+11.053) | 0 (+2.436) | 0 / 0 / 0 / 0 | 0 / 1 / 2 / 1 |
| AW ADD → AD ADD | 56 / 56 | 0.5 | 0 (+2.137) | 0 (+1.356) | 0 (+0.344) | 0 (+0.004) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| AW ADD → AD ADD | 56 / 56 | 1.0 | 20 (+7.549) | 3 (+3.820) | 0 (+1.144) | 0 (+0.091) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| AW ADD → AD ADD | 56 / 56 | 1.5 | 40 (+12.888) | 20 (+7.543) | 0 (+2.457) | 0 (+0.309) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| AW ADD → AD ADD | 56 / 56 | 2.0 | 46 (+15.247) | 38 (+11.376) | 5 (+3.911) | 0 (+0.628) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| AW SUB → AD SUB | 50 / 50 | 0.5 | 0 (+2.493) | 0 (+1.489) | 0 (+0.252) | 0 (+0.069) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| AW SUB → AD SUB | 50 / 50 | 1.0 | 23 (+9.519) | 4 (+4.501) | 0 (+1.406) | 0 (+0.162) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| AW SUB → AD SUB | 50 / 50 | 1.5 | 37 (+14.355) | 21 (+8.651) | 3 (+3.445) | 0 (+0.305) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| AW SUB → AD SUB | 50 / 50 | 2.0 | 39 (+15.928) | 32 (+12.238) | 6 (+5.115) | 0 (+0.515) | 0 / 0 / 0 / 0 | 0 / 1 / 1 / 0 |
| BD ADD → BW ADD | 54 / 56 | 0.5 | 6 (+4.842) | 1 (+2.571) | 0 (+1.046) | 0 (+0.158) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BD ADD → BW ADD | 54 / 56 | 1.0 | 37 (+12.810) | 21 (+7.526) | 3 (+3.024) | 0 (+0.447) | 0 / 0 / 0 / 0 | 1 / 0 / 1 / 0 |
| BD ADD → BW ADD | 54 / 56 | 1.5 | 42 (+16.358) | 35 (+12.487) | 9 (+5.508) | 0 (+0.943) | 2 / 1 / 0 / 0 | 0 / 0 / 1 / 0 |
| BD ADD → BW ADD | 54 / 56 | 2.0 | 40 (+17.478) | 42 (+15.650) | 11 (+7.460) | 0 (+1.598) | 6 / 1 / 0 / 0 | 0 / 1 / 1 / 0 |
| BD SUB → BW SUB | 44 / 50 | 0.5 | 1 (+4.333) | 0 (+2.028) | 0 (+0.682) | 0 (-0.005) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BD SUB → BW SUB | 44 / 50 | 1.0 | 28 (+15.886) | 6 (+7.123) | 0 (+3.075) | 0 (+0.135) | 4 / 2 / 0 / 0 | 0 / 0 / 0 / 0 |
| BD SUB → BW SUB | 44 / 50 | 1.5 | 31 (+20.225) | 18 (+13.469) | 7 (+7.121) | 0 (+0.506) | 3 / 4 / 0 / 0 | 0 / 1 / 0 / 0 |
| BD SUB → BW SUB | 44 / 50 | 2.0 | 32 (+20.963) | 24 (+17.938) | 13 (+9.891) | 0 (+1.135) | 3 / 5 / 0 / 0 | 0 / 2 / 0 / 0 |
| BW ADD → BD ADD | 56 / 56 | 0.5 | 1 (+3.316) | 0 (+1.925) | 0 (+0.504) | 0 (+0.003) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BW ADD → BD ADD | 56 / 56 | 1.0 | 37 (+10.232) | 16 (+5.932) | 0 (+1.657) | 0 (+0.137) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BW ADD → BD ADD | 56 / 56 | 1.5 | 45 (+13.733) | 37 (+10.641) | 5 (+3.357) | 0 (+0.393) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BW ADD → BD ADD | 56 / 56 | 2.0 | 46 (+14.879) | 44 (+13.601) | 9 (+4.970) | 0 (+0.747) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BW SUB → BD SUB | 50 / 50 | 0.5 | 1 (+3.297) | 0 (+1.766) | 0 (+0.100) | 0 (-0.026) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BW SUB → BD SUB | 50 / 50 | 1.0 | 33 (+12.052) | 12 (+6.137) | 1 (+1.671) | 0 (+0.019) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BW SUB → BD SUB | 50 / 50 | 1.5 | 36 (+14.909) | 28 (+11.428) | 5 (+4.304) | 0 (+0.206) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| BW SUB → BD SUB | 50 / 50 | 2.0 | 35 (+15.350) | 35 (+14.773) | 13 (+6.010) | 0 (+0.546) | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |

</details>

## T3 · E2 selective restoration on digit ADD

R1 replaces only the last position at y23, then reruns MLP23. R2 forms P₆ from the right singular vectors of the eight clean, operand-residualized h23 ADD centroids (relative threshold 10⁻⁹). It adds P₆(h_clean − h_deleted) to h_deleted. The other 1530 coordinates in an adapted orthonormal frame remain corrupted. Both use the **deleted** prefix keys and values through layer 27, including effects of ongoing deletion at 23–27. Causal masking makes this equivalent to live prefix recomputation. In particular, a prefix MLP edit at 27 cannot affect the simultaneous readout.

The two wrong donors rotate the 36 rows by eight places, a bijection changing every label. R1 orth uses a Gaussian orthogonal to the clean-minus-corrupt correction with the same norm. Replay leaves h23 corrupted. “Lost rescued” counts recovered originally correct prompts lost on deletion. “Wrong label wins” scores the rotated answer for every condition. All Δ columns are relative to native.

| Model | Branch | Correct | Lost rescued | Δ log P | Δ margin | Wrong label wins |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| B | replay | 21 | 0 | -0.44645 | -0.67805 | 0 |
| B | R1 | 34 | 13 | -0.00206 | +0.00135 | 0 |
| B | R1_wrong | 0 | 0 | -2.33492 | -3.10474 | 34 |
| B | R1_orth | 21 | 1 | -0.44181 | -0.66815 | 0 |
| B | R2 | 26 | 5 | -0.25871 | -0.41762 | 0 |
| B | R2_wrong | 1 | 0 | -1.98173 | -2.40694 | 12 |
| I | replay | 26 | 0 | -0.44389 | -0.78612 | 0 |
| I | R1 | 35 | 9 | -0.00021 | -0.00013 | 0 |
| I | R1_wrong | 0 | 0 | -2.75892 | -3.85515 | 35 |
| I | R1_orth | 26 | 2 | -0.46037 | -0.80464 | 0 |
| I | R2 | 30 | 4 | -0.25041 | -0.48352 | 0 |
| I | R2_wrong | 1 | 0 | -2.26583 | -2.92453 | 15 |

**R1 recovers the entire vector of 36 native top IDs in both models.** In contrast, the equal-norm control replaces a few losses with different losses, with zero net gain. The mismatched y23 yields the rotated answer on 34/36 and 35/36. The readout has enough prompt-specific information for rescue even while later prefix processing remains corrupted.

**R2 is a partial, label-sensitive rescue.** B recovers rows 7, 9, 15, 20 and 27. I recovers 2, 4, 16 and 27 (zero-based JSON indices). The wrong-label replacement recovers none and makes the rotated answer win 12/36 and 15/36 times. R2 uses a clean activation from the same prompt, without adding a centroid selected by the true answer. The subspace itself was fitted with labels on the same ADD panel. Wrong-label controls show the subspace can inject answer information. They do not distinguish a natural mediator from a prompt-specific corrective write, or identify a fraction of the total causal effect.

### R3 · Band interventions on ADD

“omit” deletes q **only** in the named inclusive range. “restore” keeps q only there while deleting it everywhere else. Native calculations in a restored band use the live input arriving from earlier layers. No clean prefix state is pasted in. The operands row deletes at a and b only. Value and gate rows split the feedback as defined below. Gains and losses are relative to native.

| Model | Scope | Correct | Gain / loss | Δ log P | Δ margin | Pre-MLP U | Post-MLP U |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B | native | 34 | 0 / 0 | +0.00000 | +0.00000 | 0.09371 | 0.29478 |
| B | delete | 21 | 0 / 13 | -0.44645 | -0.67805 | 0.09173 | 0.25290 |
| B | omit_0_11 | 21 | 0 / 13 | -0.37117 | -0.55525 | 0.08647 | 0.25405 |
| B | omit_12_22 | 34 | 0 / 0 | -0.02568 | -0.07690 | 0.10924 | 0.30448 |
| B | omit_23_27 | 34 | 0 / 0 | -0.00106 | -0.00176 | 0.09371 | 0.29478 |
| B | restore_0_11 | 34 | 0 / 0 | -0.02659 | -0.07845 | 0.10924 | 0.30448 |
| B | restore_12_22 | 21 | 0 / 13 | -0.37302 | -0.55805 | 0.08647 | 0.25405 |
| B | restore_23_27 | 21 | 0 / 13 | -0.44523 | -0.67629 | 0.09173 | 0.25290 |
| B | operands | 21 | 0 / 13 | -0.35294 | -0.56999 | 0.09054 | 0.25436 |
| B | value | 25 | 0 / 9 | -0.25290 | -0.39035 | 0.09958 | 0.27753 |
| B | gate | 31 | 0 / 3 | -0.13549 | -0.23352 | 0.09742 | 0.28309 |
| I | native | 35 | 0 / 0 | +0.00000 | +0.00000 | 0.10122 | 0.31278 |
| I | delete | 26 | 0 / 9 | -0.44389 | -0.78612 | 0.09530 | 0.26330 |
| I | omit_0_11 | 29 | 0 / 6 | -0.33341 | -0.59738 | 0.09169 | 0.26962 |
| I | omit_12_22 | 34 | 0 / 1 | -0.06127 | -0.14968 | 0.11682 | 0.32045 |
| I | omit_23_27 | 35 | 0 / 0 | -0.00133 | -0.00250 | 0.10122 | 0.31278 |
| I | restore_0_11 | 34 | 0 / 1 | -0.06234 | -0.15167 | 0.11682 | 0.32045 |
| I | restore_12_22 | 29 | 0 / 6 | -0.33578 | -0.60130 | 0.09169 | 0.26962 |
| I | restore_23_27 | 26 | 0 / 9 | -0.44236 | -0.78378 | 0.09530 | 0.26330 |
| I | operands | 29 | 0 / 6 | -0.34730 | -0.65551 | 0.09493 | 0.26810 |
| I | value | 30 | 0 / 5 | -0.23032 | -0.43352 | 0.10440 | 0.29113 |
| I | gate | 34 | 0 / 1 | -0.11655 | -0.24451 | 0.10597 | 0.30552 |

**Layers 0–11 dominate this split.** Preserving just that band recovers 34/36 in each model. Deleting only that band leaves 21/36 and 29/36, with a large h23 U loss despite a smaller y23 U change. The I middle band contributes an additional vulnerability and the early-only effect does not reproduce the full I loss. Keeping only the last band rescues no accuracy and leaves U at the corrupted value. This localizes a major early prefix contribution at the tested resolution. It does not track a particular operand feature through the network. The middle-only deletion can even increase U while reducing confidence.

## T3 · E3 autopsy of the Q gain

### All changed SUB prompts

Every one of Q’s **12 native errors** on disjoint SUB was token 16, the digit `1`. There were seven wrong-to-right changes, zero regressions and zero wrong-to-different-wrong changes. The five remaining errors are 6−1, 7−1, 7−2, 8−1 and 8−3. In the table, “b” means the prediction also equals the subtrahend and “low” means one below truth. No native error in the seven equals a or a+b, and no error is a format token. Overlaps alone cannot diagnose copying. Every printed equation has a final space in the actual prompt. The last column gives the predicted digit on deleting each band separately.

| Index | Prompt | Token (ID) | Correct (ID) | Coincidences | Margin | Δ log P | Delete alone 0 / 8 / 16 / 20 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 38 | 4 - 1 = | 1 (16) | 3 (18) | b | -0.16761 → 0.41579 | +0.47535 | 3 / 3 / 1 / 1 |
| 41 | 5 - 1 = | 1 (16) | 4 (19) | b | -0.18840 → 0.05433 | +0.18787 | 1 / 1 / 1 / 1 |
| 46 | 6 - 2 = | 1 (16) | 4 (19) | — | -0.12563 → 0.25261 | +0.25188 | 4 / 4 / 1 / 1 |
| 57 | 8 - 2 = | 1 (16) | 6 (21) | — | -0.28770 → 0.30227 | +0.49965 | 6 / 6 / 1 / 1 |
| 63 | 9 - 1 = | 1 (16) | 8 (23) | b | -0.23750 → 0.49169 | +0.60430 | 8 / 8 / 1 / 1 |
| 64 | 9 - 2 = | 1 (16) | 7 (22) | — | -0.15062 → 0.72571 | +0.78227 | 7 / 7 / 1 / 1 |
| 69 | 9 - 7 = | 1 (16) | 2 (17) | low | -0.09050 → 0.49608 | +0.38657 | 2 / 2 / 1 / 1 |

### Which depth interval matters?

In Q the U columns use y20 and h20 on **all 32** disjoint rows. “Seven” refers to the exact full-deletion winners. Δ vs 1 is the change in true-minus-1 logit.

| Model | Scope | Correct | Gain / loss | Δ log P | Δ margin | Pre-MLP U | Post-MLP U | Seven correct | Seven Δ vs 1 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Q | native | 20 | 0 / 0 | +0.00000 | +0.00000 | 0.02966 | 0.05777 | 0 | +0.00000 |
| Q | delete | 27 | 7 / 0 | +0.30252 | +0.35792 | 0.06277 | 0.12918 | 7 | +0.56949 |
| Q | omit_0_7 | 26 | 6 / 0 | +0.10624 | +0.14507 | 0.04097 | 0.08218 | 6 | +0.25219 |
| Q | omit_8_15 | 27 | 7 / 0 | +0.23706 | +0.28296 | 0.04928 | 0.10051 | 6 | +0.31102 |
| Q | omit_16_19 | 20 | 0 / 0 | +0.00015 | -0.00106 | 0.02978 | 0.05810 | 0 | -0.00000 |
| Q | omit_20_23 | 20 | 0 / 0 | -0.00009 | -0.00030 | 0.02966 | 0.05777 | 0 | -0.00056 |
| Q | restore_0_7 | 27 | 7 / 0 | +0.23696 | +0.28116 | 0.04938 | 0.10092 | 6 | +0.31084 |
| Q | restore_8_15 | 26 | 6 / 0 | +0.10537 | +0.14312 | 0.04103 | 0.08234 | 6 | +0.25160 |
| Q | restore_16_19 | 27 | 7 / 0 | +0.30356 | +0.35998 | 0.06278 | 0.12907 | 7 | +0.56947 |
| Q | restore_20_23 | 27 | 7 / 0 | +0.30313 | +0.35905 | 0.06277 | 0.12918 | 7 | +0.57105 |
| Q | operands | 17 | 0 / 3 | -0.04847 | -0.08844 | 0.03615 | 0.07107 | 0 | +0.00510 |
| Q | value | 27 | 7 / 0 | +0.34120 | +0.42205 | 0.06093 | 0.12797 | 7 | +0.55509 |
| Q | gate | 21 | 1 / 0 | -0.01875 | -0.03089 | 0.03167 | 0.06089 | 1 | +0.00742 |

**0–7 and 8–15 contribute overlapping gains.** Deleting 0–7 alone corrects six. Deleting 8–15 alone gives the same total as full deletion but fixes 7−2 (index 51) in place of 5−1 (41). The 5−1 margins are −0.0156 with early-only deletion, −0.1070 with 8–15 only and +0.0543 with full deletion. Keeping either early band intact while deleting the rest also misses 5−1. For 7−2, 8–15 alone yields +0.0541 and full deletion yields −0.1520. Neither late band alone changes accuracy. No individual tested band reproduces the whole winning set.

The h20 increment rises from 0.02811 to 0.06641, with a change already evident at y20. Q’s ADD h20 U also increases slightly despite worse accuracy, a counterexample to ranking causal benefit by U alone.

### Logit lens at every layer

Each cell reads native / deletion. Apply the model’s own final RMSNorm and tied head to the last-position h state of each layer, then take true minus the highest other vocabulary logit. The JSON also stores each competitor, log probability and true-minus-1 gap in `models.Q.q.lens`, indexed by layer, condition [native, deletion], then SUB panel order. The final lens scores agree with the deployed exit up to FP32 batch effects.

<details>
<summary>All 24 layers and all seven changed prompts</summary>

| h | SUB mean | Focus mean | 38 | 41 | 46 | 57 | 63 | 64 | 69 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | -16.962 / -16.962 | -16.583 / -16.583 | -18.53 / -18.53 | -15.73 / -15.73 | -15.62 / -15.62 | -17.90 / -17.90 | -16.88 / -16.88 | -15.67 / -15.67 | -15.76 / -15.76 |
| 1 | -21.689 / -21.644 | -21.201 / -21.165 | -22.71 / -22.69 | -20.82 / -20.79 | -20.38 / -20.33 | -21.80 / -21.76 | -21.91 / -21.88 | -18.84 / -18.81 | -21.94 / -21.89 |
| 2 | -19.278 / -19.203 | -18.576 / -18.503 | -19.96 / -19.89 | -18.11 / -18.06 | -17.52 / -17.31 | -20.18 / -20.09 | -19.10 / -19.09 | -16.26 / -16.18 | -18.90 / -18.90 |
| 3 | -19.748 / -20.383 | -19.397 / -19.995 | -21.49 / -21.98 | -19.30 / -19.84 | -18.33 / -18.79 | -21.26 / -22.07 | -20.00 / -20.63 | -17.23 / -17.85 | -18.16 / -18.80 |
| 4 | -22.898 / -23.115 | -22.045 / -22.177 | -23.56 / -23.36 | -20.56 / -20.48 | -20.94 / -21.16 | -23.08 / -23.21 | -21.88 / -22.04 | -20.20 / -20.41 | -24.09 / -24.58 |
| 5 | -12.885 / -12.809 | -12.441 / -12.393 | -13.24 / -13.21 | -12.10 / -11.95 | -11.75 / -11.74 | -14.18 / -14.10 | -12.46 / -12.57 | -10.38 / -10.27 | -12.99 / -12.91 |
| 6 | -15.733 / -15.629 | -15.439 / -15.259 | -15.80 / -15.43 | -15.12 / -14.92 | -14.71 / -14.78 | -17.52 / -17.34 | -15.95 / -15.68 | -13.61 / -13.40 | -15.36 / -15.26 |
| 7 | -21.359 / -21.403 | -20.250 / -20.214 | -20.22 / -20.15 | -19.66 / -19.53 | -19.96 / -19.74 | -21.61 / -21.37 | -19.71 / -19.88 | -18.22 / -18.30 | -22.38 / -22.53 |
| 8 | -19.027 / -19.509 | -18.213 / -18.543 | -19.46 / -19.75 | -18.04 / -18.18 | -17.16 / -17.60 | -19.46 / -19.69 | -18.20 / -18.50 | -16.18 / -16.48 | -18.99 / -19.61 |
| 9 | -19.301 / -19.201 | -18.468 / -18.411 | -20.84 / -20.41 | -18.25 / -17.74 | -16.99 / -17.05 | -19.74 / -19.71 | -18.78 / -18.76 | -16.38 / -16.73 | -18.30 / -18.47 |
| 10 | -14.191 / -14.044 | -13.432 / -13.467 | -15.28 / -15.48 | -12.88 / -12.78 | -11.53 / -11.46 | -14.78 / -14.59 | -13.47 / -13.77 | -11.80 / -12.13 | -14.27 / -14.06 |
| 11 | -14.230 / -14.834 | -13.438 / -14.014 | -15.08 / -15.12 | -12.95 / -13.29 | -12.80 / -13.71 | -14.26 / -14.88 | -13.82 / -14.51 | -11.77 / -12.56 | -13.39 / -14.03 |
| 12 | -13.608 / -14.304 | -12.819 / -13.594 | -14.43 / -14.53 | -12.11 / -12.73 | -11.69 / -12.62 | -13.95 / -14.62 | -13.08 / -14.23 | -10.89 / -11.94 | -13.60 / -14.48 |
| 13 | -13.384 / -13.710 | -12.620 / -12.884 | -13.88 / -13.74 | -11.84 / -12.45 | -12.00 / -12.60 | -13.56 / -13.62 | -12.74 / -13.10 | -10.68 / -11.01 | -13.64 / -13.67 |
| 14 | -18.314 / -18.153 | -16.962 / -16.755 | -19.93 / -19.83 | -17.11 / -17.22 | -17.75 / -17.83 | -17.45 / -16.94 | -14.95 / -14.59 | -14.95 / -14.47 | -16.60 / -16.40 |
| 15 | -15.742 / -15.095 | -14.315 / -13.835 | -16.89 / -16.24 | -13.84 / -13.54 | -14.20 / -14.00 | -14.46 / -13.95 | -12.11 / -11.71 | -12.75 / -12.51 | -15.95 / -14.90 |
| 16 | -9.614 / -9.885 | -9.428 / -9.462 | -10.96 / -9.59 | -8.54 / -8.81 | -6.70 / -7.15 | -8.59 / -9.03 | -9.73 / -10.03 | -9.76 / -10.53 | -11.72 / -11.09 |
| 17 | -8.753 / -8.571 | -8.460 / -7.831 | -11.23 / -9.62 | -8.44 / -8.04 | -9.64 / -10.54 | -8.85 / -8.70 | -9.58 / -6.98 | -7.47 / -6.02 | -4.01 / -4.91 |
| 18 | -10.818 / -10.468 | -10.426 / -9.922 | -13.28 / -12.06 | -10.65 / -10.53 | -12.27 / -12.67 | -9.48 / -8.69 | -11.50 / -10.40 | -9.60 / -8.86 | -6.20 / -6.25 |
| 19 | -6.335 / -5.361 | -6.932 / -5.847 | -10.26 / -7.11 | -8.72 / -7.75 | -4.89 / -5.42 | -4.14 / -3.83 | -9.66 / -7.84 | -5.74 / -5.11 | -5.11 / -3.89 |
| 20 | -2.573 / -0.886 | -3.500 / -1.203 | -5.81 / -2.02 | -6.30 / -5.46 | -1.45 / -0.63 | -1.72 / -0.02 | -4.16 / -1.15 | -1.22 / 1.11 | -3.85 / -0.24 |
| 21 | 0.208 / 1.273 | -0.252 / 1.175 | -1.40 / -0.18 | -0.82 / -0.38 | 0.69 / 1.46 | 0.19 / 1.18 | -0.10 / 2.24 | 0.74 / 2.28 | -1.05 / 1.62 |
| 22 | 0.975 / 1.872 | 0.770 / 2.103 | 0.29 / 2.52 | 1.38 / 1.94 | 1.43 / 1.66 | 0.35 / 1.55 | 0.71 / 2.53 | 0.73 / 2.72 | 0.49 / 1.82 |
| 23 | 0.218 / 0.576 | -0.178 / 0.391 | -0.17 / 0.42 | -0.19 / 0.05 | -0.13 / 0.25 | -0.29 / 0.30 | -0.24 / 0.49 | -0.15 / 0.73 | -0.09 / 0.50 |

</details>

At h20 the seven-prompt mean margin improves from −3.500 to −1.203. At h21 the edited mean is positive. **At h22 all seven native lens predictions are already correct**, yet all seven revert to 1 by h23. The edited seven are also correct at h22 and remain correct after the last block. Native and edited mean margins on the seven both shrink in the last block. Earlier deletion supplies extra margin that survives this contraction. The intermediate lens is a diagnostic. It does not show that layer 22 actually emits an answer, or that the last MLP alone causes the reversal.

### Which prefix position?

The following matched position comparison uses the pinned [W13-A results](w13a_results.json), `models.Q.E4.scopes`, with the identical panel and eight equal-norm orthogonal controls per scope. W14-A independently replays the full-prefix and two-operand interventions. Control ranges list minimum / maximum. Gained and lost IDs are prompt indices.

| Q position | Correct | Δ log P | Control correct range | Control Δ log P range | Gained IDs | Lost IDs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| a | 20 | +0.00272 | 19 / 20 | -0.09453 / -0.02428 | — | — |
| operator | 26 | +0.27969 | 15 / 21 | -0.15871 / +0.02954 | 38, 46, 57, 63, 64, 69 | — |
| gap | 21 | +0.07723 | 18 / 20 | -0.03972 / +0.01364 | 64 | — |
| b | 15 | -0.05569 | 16 / 19 | -0.06002 / -0.00888 | — | 36, 52, 61, 65, 66 |
| operands_ab | 17 | -0.04847 | 14 / 19 | -0.12304 / -0.04993 | — | 36, 65, 66 |
| prefix_only | 27 | +0.30252 | 13 / 17 | -0.24279 / -0.04837 | 38, 41, 46, 57, 63, 64, 69 | — |

Deleting at the minus token accounts for six corrections on its own and exceeds every matched control. The two-operand edit costs three successes. A simple over-damping of the two operands predicts the wrong direction here. Operator sensitivity after the first operand is consistent with a contextual effect on the subtraction readout. The position, depth and value tests are separate experiments. They do not establish that deleting the value contribution at the operator in layers 0–15 alone would suffice.

### Local SwiGLU sign versus downstream sign

Let s and t be the SiLU gate outputs at x and y using their actual separate RMSNorms, b and c the corresponding up-projection values and D the down projection. The two finite terms average the two orders of replacing the endpoints.

- Value contributes D[((s + t)/2) ⊙ (c − b)].
- Gate contributes D[((b + c)/2) ⊙ (t − s)].

Their sum is MLP(y) − MLP(x). Project each onto a with denominator ‖a‖² to get gᵥ and gᵍ. A value-only intervention subtracts 1[g < 0] gᵥ a and the gate-only intervention uses gᵍ instead. These retain signed components on opposition sites. Each run recomputes its own mask. Their **downstream** effects need not add. Local q never has a positive coefficient by definition. The sign relevant to correct prediction must be measured downstream.

The unit for local signs is a native prefix position × layer × prompt. Each row covers four positions at all 28 or 24 layers. Pooling weights each occurrence, including shared prefix nodes. “q · contrast” projects the local write onto the raw unembedding difference true minus 1, without propagating to the readout. The final two columns instead measure the live deletion at the readout. The seven prompts are selected by Q’s outcome and reused unchanged on B and I.

<details>
<summary>Local signs and downstream changes for the seven prompts</summary>

| Model | Units | g < 0 | Value < 0 | Mean g | Mean value | Mean gate | Mean q · contrast | Δ margin | Δ vs 1 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B | 784 pooled | 624 | 635 | +0.15826 | -0.07664 | +0.23490 | -0.05601 | -0.30755 | -0.30755 |
| B | 38 | 91 | 93 | +0.21945 | -0.02683 | +0.24628 | -0.00082 | -0.27087 | -0.27087 |
| B | 41 | 88 | 89 | +0.15115 | -0.08508 | +0.23623 | -0.09478 | -0.35092 | -0.35092 |
| B | 46 | 89 | 91 | +0.16312 | -0.08139 | +0.24451 | -0.06192 | -0.18505 | -0.18505 |
| B | 57 | 89 | 91 | +0.09754 | -0.09548 | +0.19301 | -0.08644 | -0.38979 | -0.38979 |
| B | 63 | 89 | 91 | +0.16142 | -0.08242 | +0.24384 | -0.07214 | -0.73565 | -0.73565 |
| B | 64 | 89 | 91 | +0.16142 | -0.08242 | +0.24384 | -0.09130 | -0.28319 | -0.28319 |
| B | 69 | 89 | 89 | +0.15372 | -0.08288 | +0.23660 | +0.01537 | +0.06262 | +0.06262 |
| I | 784 pooled | 628 | 639 | +0.16258 | -0.08315 | +0.24573 | -0.05916 | -0.32829 | -0.32829 |
| I | 38 | 91 | 94 | +0.22917 | -0.03219 | +0.26136 | +0.00082 | -0.18694 | -0.18694 |
| I | 41 | 88 | 90 | +0.15900 | -0.09155 | +0.25055 | -0.10433 | -0.30886 | -0.30886 |
| I | 46 | 90 | 91 | +0.16313 | -0.08896 | +0.25209 | -0.06478 | -0.17728 | -0.17728 |
| I | 57 | 90 | 92 | +0.10176 | -0.10080 | +0.20257 | -0.09567 | -0.33690 | -0.33690 |
| I | 63 | 90 | 91 | +0.16142 | -0.08986 | +0.25128 | -0.07319 | -0.71532 | -0.71532 |
| I | 64 | 90 | 91 | +0.16142 | -0.08986 | +0.25128 | -0.09171 | -0.43763 | -0.43763 |
| I | 69 | 89 | 90 | +0.16217 | -0.08881 | +0.25098 | +0.01476 | -0.13508 | -0.13508 |
| Q | 672 pooled | 555 | 527 | -0.28471 | -0.23276 | -0.05195 | +0.01085 | +0.56949 | +0.56949 |
| Q | 38 | 73 | 66 | -0.21219 | -0.17778 | -0.03441 | +0.00624 | +0.58340 | +0.58340 |
| Q | 41 | 79 | 76 | -0.28406 | -0.23983 | -0.04423 | +0.00859 | +0.24273 | +0.24273 |
| Q | 46 | 80 | 78 | -0.29382 | -0.24571 | -0.04811 | +0.01093 | +0.37824 | +0.37824 |
| Q | 57 | 80 | 76 | -0.29920 | -0.23858 | -0.06061 | +0.01385 | +0.58997 | +0.58997 |
| Q | 63 | 82 | 78 | -0.31090 | -0.24498 | -0.06592 | +0.01649 | +0.72919 | +0.72919 |
| Q | 64 | 82 | 78 | -0.31090 | -0.24498 | -0.06592 | +0.01724 | +0.87633 | +0.87633 |
| Q | 69 | 79 | 75 | -0.28193 | -0.23750 | -0.04443 | +0.00265 | +0.58657 | +0.58657 |

</details>

Mean value gain is negative in **all three** models. The full mean g in B/I is positive despite a majority of negative entries because some positive gains are large. The local raw q projection on the seven is positive on average in Q and negative in B/I. Reading local signs as direct answer effects would give the wrong prediction. The table below instead removes the indicated signal in a live forward.

| Model | Scope | Focus correct | Focus Δ log P | Focus Δ margin | Focus Δ vs 1 | All SUB Δ margin |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| B | delete | 7 | -0.21953 | -0.30755 | -0.30755 | -0.27918 |
| B | value | 7 | -0.12329 | -0.15269 | -0.15269 | -0.14995 |
| B | gate | 7 | -0.04084 | -0.06700 | -0.06700 | -0.03773 |
| B | operands | 7 | -0.16451 | -0.25576 | -0.25576 | -0.29655 |
| I | delete | 7 | -0.18033 | -0.32829 | -0.32829 | -0.32362 |
| I | value | 7 | -0.08914 | -0.15628 | -0.15628 | -0.16364 |
| I | gate | 7 | -0.03809 | -0.07440 | -0.07440 | -0.05318 |
| I | operands | 7 | -0.14082 | -0.29153 | -0.29153 | -0.34110 |
| Q | delete | 7 | +0.45541 | +0.56949 | +0.56949 | +0.35792 |
| Q | value | 7 | +0.45750 | +0.55509 | +0.55509 | +0.42205 |
| Q | gate | 1 | +0.00088 | +0.00742 | +0.00742 | -0.03089 |
| Q | operands | 0 | -0.00744 | +0.00510 | +0.00510 | -0.08844 |

**The downstream effect reverses across models.** Token 1 is the strongest wrong token on these seven both before and after full deletion in all three models. Since log P(1) = log P(true) − (logit_true − logit_1), Q’s mean log P(true) rises 0.45541 and mean log P(1) falls 0.11408. B and I lose 0.21953 and 0.18033 on truth while log P(1) rises 0.08802 and 0.14796. B has an exception at 9−7. The other six B margins and all seven I margins fall.

Deleting just the signed value contribution on negative-g sites corrects all seven in Q and matches the full-deletion SUB top IDs. Gate-only fixes 9−7 alone. B and I both lose margin under value deletion. This supports a checkpoint-dependent effect on true-versus-1 competition. It does not establish global suppression of token 1. On the seven disjoint prompts where **1 is correct**, Q’s mean log P(1) actually rises from −0.98021 to −0.69831.

## Puzzle artwork · A direction and its readout

The [earlier geometric account](SOP27_WHY_PEEL_NEURAL_ARRANGEMENT_MASTER.md) distinguishes the residual state, the update field and the downstream effect of a perturbation. Here the local opposing write is q, the state being repaired is the last-position residual, and the measured output is a competition between vocabulary rows. A projection answers a question about just one of these.

For a cut c, let F_c map its state through the remaining blocks and let R be the matrix of answer rows. A direct exit ranks those answers by R diag(γ) h because its denominator is common and positive. A strict-null edit leaves their ordering fixed at that exit. At an earlier cut, the relevant difference is R diag(γ)[F_c(h + Δ) − F_c(h)]. Nothing forces this to vanish. The few reverse strict-null successes demonstrate the distinction. Conversely, the large perpendicular energy gives no guarantee of a win. In the strongest spoken example, combining the two orthogonal components changes the logit difference more than the sum of their isolated effects.

The same distinction explains why the local opposition coefficient cannot decide whether subtraction benefits. A prefix edit reaches the final token by later attention. The y23 repair shows where the ADD failure can be reversed. The Q lens shows that a favorable answer at h22 can still lose at the exit. Together these observations favor testing the entire downstream calculation before naming a direction an arithmetic representation or a feedback mechanism helpful to the model.

## T4 · Certificate ledger

Each certificate concerns the specified model, prompts, cut, control and amplitude. Byte parity certifies reproducibility of this calculation. It supplies no independent samples of models or tasks.

| Claim | T1 · Identity or baseline | T2 · Metric or variation | T3 · Intervention evidence | T4 |
|---|---|---|---|---|
| Digit ADD → spoken SUB requires the combination here | 150 eligible per model | Union energy 26.00% / 25.67% | Full 30/48, either component 0/0 at h23, positive logit interaction | CERTIFIED_BEDROCK |
| Either isolated component explains those word wins on its own | Same vector and gain | Separate and joint projections | Neither reaches a single target | FALSE_BEDROCK_SUSPECT |
| A strict answer-row null can steer some reverse trials upstream | W ADD → D SUB | Raw and gain-weighted null | 4/1 h23, 0/0 y27 and h27 | CERTIFIED_BEDROCK |
| A single abstract magnitude code or a direct MLP23-only word write | h23 includes y23 | Energy and behavioral effects differ | Mixed response across directions and cuts | OPEN_BOUNDARY |
| Operand spelling change is necessary | Identical digit operands and operator | Two templates, two directions, four gains | Both directions steer under shared spelling | FALSE_BEDROCK_SUSPECT |
| Cross-format steering with operand spelling fixed | Shared examples and quote | Both-correct subset at α = 1 | 154/137 and 104/108 wins, zero random | CERTIFIED_BEDROCK |
| y23 suffices for prompt-specific ADD repair | Deleted prefix live | Native IDs and Δ log P | All 36 native IDs restored in each, zero correct with wrong y23 | CERTIFIED_BEDROCK |
| Rank 6 explains all ADD losses | 13/9 lost | Correct vs rotated labels | Only 5/4 rescues, wrong projection steers 12/15 to rotated labels | FALSE_BEDROCK_SUSPECT |
| Early band dominates tested ADD split | Three complementary bands | Confidence and h23 U | Keeping 0–11 alone yields 34/36 in each model | CERTIFIED_BEDROCK |
| Unique natural mediator, exact operand feature or causal percentage | Label-fitted span | Same-prompt corrective intervention | Wrong-label steering and nonlinear paths remain possible | OPEN_BOUNDARY |
| SUB immunity or equal loss hidden purely by margin | Both stay 32/32 | Larger margins and smaller Δ log P and U losses | 31/32 lose confidence in each | FALSE_BEDROCK_SUSPECT |
| Q gain comes from seven 1 errors, reproduced by value deletion | 20/32 native | Full-vocabulary lens and margins | Same seven gains, no losses, gate-only one | CERTIFIED_BEDROCK |
| One band reproduces Q’s exact seven, or operand deletion suffices | Four depth bands | Identities and counts | 8–15 substitutes 7−2 for 5−1, operands give 17/32 | FALSE_BEDROCK_SUSPECT |
| A specific operator × layer × value circuit explains the inversion | Six operator-only gains | Separate position, depth and branch tests | The intersection and the reason for the checkpoint difference remain untested | OPEN_BOUNDARY |

## Reproduction and numerical audit

Run from `scratch/lpi206_ml_campaign`. All probe executions use the 12 GiB host guard. The probe rechecks its AST, validates the W13-A hash `4b348cdd1f4c84bf6581ef16253bc2a28e76ccd0358657a47331d53aac4e5f54`, hashes each pinned checkpoint and runs offline CPU FP32 with six compute threads. FP64 is used for geometry and probability reductions. No Assert nodes occur in the probe. Timings live outside the sorted, newline-terminated JSON.

```bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
export GOMP_CPU_AFFINITY='0-3 5-6' OMP_PROC_BIND=true
export MALLOC_MMAP_THRESHOLD_=536870912 MALLOC_TRIM_THRESHOLD_=1073741824
guard="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
py=${PYTHON:-python3}
probe=scripts/probe_w14a_unembed_scalpel_and_q_inversion.py
out=$(mktemp -d)
run_w14a_mode() {
  local mode=$1
  shift
  time python3 -I -B "$guard" --exec --min-mem-gib 12 -- "$py" "$@" "$probe"
  cp w14a_results.json "$out/$mode.json"
}
run_w14a_mode A -I -B
run_w14a_mode B -I -O -B
run_w14a_mode C -I -B -W error
cmp "$out/A.json" "$out/B.json"
cmp "$out/A.json" "$out/C.json"
cmp "$out/B.json" "$out/C.json"
sha256sum "$out"/*.json w14a_results.json "$probe"
python3 -I -B -c 'import ast,sys,pathlib
tree=ast.parse(pathlib.Path(sys.argv[1]).read_text())
print(sum(isinstance(n,ast.Assert) for n in ast.walk(tree)))' "$probe"
```

The first two error columns compare the deletion Δ log P to W13-A and the 30 selected clean logits to the unchanged suffix replay. Closure measures max |g − gᵥ − gᵍ|. Raw dots measure the raw complement against the 30 answer rows. Effective dots measure the strict complement against the 30 gain-weighted rows. FP32 columns use the cast patch before addition, so rounding of the recipient state is a separate source of error. Norm is maximum relative energy-control length error. Cosine is against the full contrast. For the R1 orthogonal edit the maximum cosine was 7.46 × 10⁻⁹ or less and relative norm error below 2.39 × 10⁻⁷. Exact orthogonality is a property of the mathematical operator. Floating-point execution is verified to tolerance.

| Model | Δ log P replay | Suffix replay | Value + gate closure | Max raw dot | Max effective dot | FP32 raw | FP32 effective | Control norm | Control cosine |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B | 1.210e-05 | 1.049e-05 | 7.752e-05 | 1.357e-14 | 3.597e-14 | 1.718e-07 | 6.166e-07 | 2.980e-07 | 9.313e-09 |
| I | 1.135e-05 | 1.335e-05 | 9.608e-05 | 9.437e-15 | 3.730e-14 | 1.125e-07 | 4.111e-07 | 2.384e-07 | 1.118e-08 |
| Q | 1.035e-05 | — | 1.344e-05 | — | — | — | — | — | — |

### R4 · 3/3 byte-identical PASS

| Mode | Guard-inclusive wall time | Result |
|---|---:|---|
| `-I -B` | 210.169 s | A |
| `-I -O -B` | 230.765 s | B equals A |
| `-I -B -W error` | 223.919 s | C equals A and B |

The three guarded runs total 664.853 s. All three pairwise `cmp` calls passed. Each snapshot and the delivery file have 1,900,569 bytes. An independent [audit](w14a_r4/verify.py) recomputed hit counts for 35,816 patch trials, checked full-donor top IDs for the three overlapping W13-A tests, reproduced the panel changes from raw data and verified the final Q lens. The [run script](w14a_r4/run.sh) retains per-mode snapshots and logs.

- JSON SHA-256 `12c9bd8e2edaa6687cfbfdd60728a13769da7f817e53a352be2ddec09776892e`
- Probe SHA-256 `45962621ab2223faa5426416ad105c4837dc85105bc292250a688aa00b38ed5f`
