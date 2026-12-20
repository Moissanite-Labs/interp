# W17-A · Value 27 causal autopsy

The final Value freeze increases forward word-target wins B 30→63 and I 48→75, and reverse digit-target wins 111→122 and 104→116. On Q, the corresponding counts are 3→9 and 119→127. This supports a direction-symmetric brake in these two particular edit tasks. Counterbalanced format steering does not show a uniform benefit across every template and panel.

The raw unembedding shifts raise the original word and lower the target word in both models. Mean word and digit scores both fall, so the observed effect is not a simple digit-versus-word preference. Final entropy and residual norm *decrease* when the live Value contribution is present. A static top-64 or top-256 freeze recovers little of the full Value-freeze count; the per-case readout-ranked top-16 has a much larger effect but is selected using each case’s target and activations. These are complementary observations, not proof that the mechanism is either purely sparse or purely distributed.

## T1 · Scope and definitions

The decoder, tokenizer, pinned model hashes, swaps and templates inherit W14/W16. B and I are 28-layer Qwen2.5-1.5B base and instruct; Q is 24-layer Qwen2.5-0.5B base, the same family. Layers are zero-based. Q uses h20 and layers 21–23; B/I use h23 and layers 24–27. The W16 forward and reverse tasks contain 150 ordered swaps drawn from 25 subtraction prompts: they are not 150 independent prompts. Full means the unit-gain ADD-centroid contrast, applied to the final-token residual with native prefix keys and values. Target counts use unrestricted-vocabulary argmax.

Each freeze substitutes the matching clean recipient trajectory at the final token; attention, gate and value all refer to the post-birth layer band. MLP26/22 and Value27/23 affect one layer. Gate denotes the SiLU gate and value the up projection. Counterbalanced template A/B, D/W, and the operand-balanced fixed swaps reproduce W14 at gain 1.0. The clean mean value is computed over the original 71 D and 71 W prompts, then substituted at the final layer; its use on the same panel is descriptive, not a held-out estimate. Zero-MLP and zero-static64 remove contributions at the final token only.

## T2 · Raw contribution and actual logits

The raw rows are means of W_U times the difference between full and value-frozen final MLP outputs, with the live gate shared. They do not include final RMS normalization. The actual output-logit differences compare the two normalized residuals, while entropy covers the entire vocabulary. Original word is the recipient’s clean-answer token. Values are B / I.

| Statistic | B | I |
|---|---:|---:|
| Raw target word | -3.870708470 | -4.487130671 |
| Raw original word | 1.807998903 | 0.781450006 |
| Raw target digit | -4.283231634 | -4.571360935 |
| Raw mean words | -1.132172973 | -1.396306944 |
| Raw mean digits | -1.716292655 | -1.605483338 |
| Entropy full | 0.596166458 | 0.473936933 |
| Entropy frozen | 0.792894554 | 0.510512746 |
| Residual norm full | 347.356760254 | 291.473340251 |
| Residual norm frozen | 357.307667847 | 300.914482015 |
| Actual target word logit, full − frozen | -0.865524457 | -1.339967868 |
| Actual original word logit, full − frozen | 1.393289363 | 1.121772855 |

The raw target and original shifts are averages; individual cases may differ. Normalization makes raw contributions and actual output-logit shifts distinct quantities. Entropy decreases rather than increasing under the live Value contribution, and the residual norm also falls on average; these measurements do not support the proposed uniform norm-increase/entropy-flattening account.

## T3 · Neuron freezes

Static rank sorts by the absolute down-projection onto the mean spaced-word minus mean bare-digit unembedding vector. Dynamic rank sorts each swap by its signed live-minus-clean value contribution along target-word minus original-word, most negative first. Dynamic rank is an oracle diagnostic that uses the same cases and target direction: it cannot establish a prompt-independent circuit. Random columns are three fixed permutations, shared across cases; all interventions leave every gate live. Rows are wins out of 150.

| k | B static | B dynamic | B random 0/1/2 | I static | I dynamic | I random 0/1/2 |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 30 | 51 | 30/30/30 | 48 | 71 | 48/48/48 |
| 4 | 30 | 66 | 30/30/30 | 48 | 79 | 47/48/48 |
| 16 | 30 | 72 | 30/30/30 | 47 | 83 | 47/47/48 |
| 64 | 33 | 74 | 30/30/30 | 51 | 85 | 47/48/48 |
| 256 | 33 | 77 | 30/30/30 | 48 | 93 | 47/47/48 |
| 1024 | 50 | 84 | 31/31/33 | 64 | 94 | 46/46/48 |
| all | 63 | 63 | 63/63/63 | 75 | 75 | 75/75/75 |

All-coordinate freezes reproduce the Value27 schedule. Increasing a selected subset need not produce monotonic counts: other coordinates can compensate. Only one static direction and three random seeds were tested; the poor static-256 result does not exclude other fixed sparse subsets or generalize beyond this panel.

## T3 · Forward, reverse and counterbalanced steering

Columns within each entry are clean / full / attention-band freeze / gate-band freeze / value-band freeze / penultimate MLP freeze / final Value freeze. The counterbalanced panels use W14’s fixed-swap design; its eligible sample size depends on the panel, rather than the 150 cases in the two cross-operation rows.

| Task | n | B | I | Q |
|---|---:|---|---|---|
| AD_ADD_to_AW_ADD | 56 | 0/38/38/12/33/36/39 | 0/38/37/6/32/35/38 | 7/7/7/7/7/7/7 |
| AD_SUB_to_AW_SUB | 50 | 0/39/40/19/40/38/40 | 0/34/34/2/35/25/36 | 6/6/6/6/6/6/6 |
| AW_ADD_to_AD_ADD | 56 | 0/25/24/5/22/4/32 | 0/20/20/0/19/5/26 | 7/7/7/7/7/7/7 |
| AW_SUB_to_AD_SUB | 50 | 0/9/11/0/15/0/19 | 0/23/23/0/25/6/29 | 6/6/6/6/6/6/6 |
| BD_ADD_to_BW_ADD | 56 | 0/42/40/4/33/33/41 | 0/38/38/3/31/28/38 | 0/6/7/1/5/3/5 |
| BD_SUB_to_BW_SUB | 50 | 0/38/38/1/30/16/34 | 0/31/35/0/25/14/30 | 0/7/6/1/8/7/7 |
| BW_ADD_to_BD_ADD | 56 | 0/37/38/5/30/12/40 | 0/37/38/4/35/9/40 | 0/34/31/2/38/22/37 |
| BW_SUB_to_BD_SUB | 50 | 0/35/35/1/32/10/35 | 0/33/32/0/33/8/35 | 0/34/33/3/36/21/35 |
| D_ADD_to_W_SUB | 150 | 0/30/33/0/35/1/63 | 0/48/52/0/42/3/75 | 0/3/3/0/12/1/9 |
| W_ADD_to_D_SUB | 150 | 0/111/112/99/107/85/122 | 0/104/106/76/103/78/116 | 0/119/117/89/111/104/127 |

Q supports the direction of the motif in the two cross-operation tasks, including 3→1 under MLP22 freeze and 119→104 in reverse, but the forward baseline is only three wins. Gate-band freezes conflate all three post-birth layers; they do not by themselves isolate a pre-final Gate switch. Q and B are related Qwen2.5 base models, not independent families.

## T3 · Clean accuracy

Counts are unrestricted-vocabulary exact answers. D/W are original digit and spoken formats; ADD uses 36 prompts and SUB uses the 32 disjoint subtraction prompts. The mean is computed using the entire D/W panel, including the evaluation prompts.

| Model | Intervention | D ADD /36 | D SUB /32 | W ADD /36 | W SUB /32 |
|---|---|---:|---:|---:|---:|
| B | mean_value | 36 | 32 | 36 | 32 |
| B | native | 34 | 32 | 36 | 32 |
| B | zero_mlp | 36 | 32 | 36 | 32 |
| B | zero_static64 | 34 | 32 | 36 | 32 |
| I | mean_value | 36 | 32 | 36 | 32 |
| I | native | 35 | 32 | 36 | 32 |
| I | zero_mlp | 36 | 32 | 36 | 32 |
| I | zero_static64 | 35 | 32 | 36 | 32 |
| Q | mean_value | 26 | 27 | 36 | 32 |
| Q | native | 19 | 20 | 36 | 32 |
| Q | zero_mlp | 25 | 28 | 36 | 32 |
| Q | zero_static64 | 27 | 27 | 36 | 32 |

## T4 · False-bedrock certificate ledger

| Claim | T1: scope | T2: measurement/check | T3: intervention/control | T4 verdict |
|---|---|---|---|---|
| E1 origin retention accounts for every case | B/I 150 ordered word-recipient swaps | raw and normalized mean target/original shifts; entropy and norm | full vs matched clean-value replacement at final token | **SUPPORTED, SCOPED** for mean directional shifts; unique mechanism and all-case claim **OPEN_BOUNDARY** |
| E1 uniform digit preference or norm-increase brake | same B/I panel | raw means, full-vocabulary entropy and residual norm | same paired freeze | **FALSE_BEDROCK_SUSPECT** for the specified predictions, not all possible format or confidence effects |
| E2 fixed static top-64 explains most of the win jump | B/I same panel, prescribed static direction | exact unrestricted argmax, per-k curves | live gate, clean value at selected coordinates; 3 fixed random controls | **FALSE_BEDROCK_SUSPECT** for this static ranking; all other fixed sparse circuits **OPEN_BOUNDARY** |
| E2 distributed bulk is the unique mechanism | static and prompt-specific rankings on B/I | oracle top-k can outperform all-coordinate freeze | random controls and all-coordinate closure | **OPEN_BOUNDARY**: static ranking needs many coordinates, but prompt-adaptive sparse subsets have effects |
| E3 direction-symmetric brake | B/I two cross-operation tasks | W14/W16 complete-token replay | final Value freeze in both directions | **CERTIFIED_BEDROCK**, scoped to observed counts; universal symmetry **OPEN_BOUNDARY** |
| E3 same effect for all fixed-format cases and clean performance | two templates and clean D/W panels | paired wins and accuracy | band, final Value, mean-value and zeroing controls | **OPEN_BOUNDARY**; template effects vary and mean replacement is in-sample |
| E4 motif transfers across families and depths | Q 24L vs B/I 28L | same h20 suffix method on Q | attention/gate/value bands and two final MLP tests | **SUPPORTED, SCOPED** for the two Q tasks; across-family and isolated-gate causality **OPEN_BOUNDARY** |

## Verification

The normal baseline and two guarded offline CPU runs `-I -O -B` and `-I -B -W error` produced the same SHA-256 `65c5b60a808a13ab908ba4ad3094098fa4627c5d5c1077e7b856a67b37c0db29`. AST bare asserts: 0. The script checks exact B/I W14 full-output replay on all ten tasks and W16 full and Value27 replay on the forward panel. Results and model-file hashes are in [JSON](w17a_results.json); executable source is [here](scripts/probe_w17a_value27_brake_peel9.py). The two finish-up runs each used a 360-second guard; the normal-run log does not record its interpreter flags. Counts and outcomes are limited to these pinned checkpoints, inputs and final-token interventions.
