# W14-C · Gauge, sign and whitening
[Peel](SOP27_WHY_PEEL_W14C_RELU2_GAUGE_AND_WHITENING.md) · [Probe](scripts/probe_w14c_relu2_gauge_and_whitening.py) · [JSON](w14c_results.json)

**R4 3/3 PASS** · offline FP32 CPU · 12 GiB guard · AST Assert 0 · pairwise cmp and sha256sum match.
Guard-inclusive `-I -B` 44.307 s, `-I -O -B` 47.423 s, `-I -B -W error` 44.447 s. Total 136.177 s.
JSON SHA-256 `6916e84ba364daf516eb15aba8e2166e317fb722f27dced3a4d8991d8da2ae39`
Probe SHA-256 `a4552ffa9e2df1b31c531bfb8befb7d1c3be15a4d0b07c8efced01cc3819dc2c`

- E1 · ReLU² (c,c⁻²) cubic and SwiGLU (c,c⁻¹) half minimize static cost. Independent channel RTN cancels exactly.
- ADD-selected tensor gauges won 7/9 and 9/9 SUB panels respectively. ReLU² cubic group-16 improved 2/9 despite Zipf 0.452 → 0.0198.
- E2 · ReLU² has zero negative coefficients. Falling coefficients still oppose updates. SwiGLU V− shares of readout negative mass were 52.24/52.53/53.06% B/I/Q.
- W14-A saved focus trace misindexed 27/28 trie positions. Corrected Q20 value −1.426, gate +0.678 on 21 negative prefix gains.
- E3 · Median whitening/polar/aware distortion 7.00/0.421/0.0158. Aware beat polar on SUB 63/63 and four-prompt KL 55/63.
- Rotation depends on covariance-weighted rounding residuals. Median Had/row 0.848 raw → 0.965 polar. Group-16 and dyadicCat5 won 63/63 polar slices.
- T4 CERTIFIED_BEDROCK · Orbit, tensor noise optimum, cone theorem, weighted spectral identity and finite panel findings.
- FALSE_BEDROCK_SUSPECT · Independent-channel gains, universal cubic wins, PSD blocking finite opposition, flatness forcing rotation blindness.
- OPEN_BOUNDARY · Global deterministic RTN optimum, one-layer mediation, full-model PTQ and speedrun training causality.
