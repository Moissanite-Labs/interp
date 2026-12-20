# W14-A · Peel 7 · 20 December 2026
[Report](SOP27_WHY_PEEL_W14A_UNEMBED_SCALPEL_AND_Q_INVERSION.md) · [Probe](scripts/probe_w14a_unembed_scalpel_and_q_inversion.py) · [JSON](w14a_results.json)
R4 **3/3 PASS** · offline FP32 CPU · 12 GiB guard · AST Assert 0 · all pairwise cmp and sha256sum match.
Guard-inclusive times were `-I -B` 210.169 s, `-I -O -B` 230.765 s and `-I -B -W error` 223.919 s (664.853 s total).
JSON SHA-256 `12c9bd8e2edaa6687cfbfdd60728a13769da7f817e53a352be2ddec09776892e`
Probe SHA-256 `45962621ab2223faa5426416ad105c4837dc85105bc292250a688aa00b38ed5f`

- B then I. Digit ADD → spoken SUB has 26.00% / 25.67% energy ∥U. Full h23 wins 30/150 and 48/150. ∥U and ⊥U each win zero. Mean logit interaction +2.818 / +3.988.
- Reverse strict null wins 4/150 and 1/150 at h23, zero at y27 and h27. Only h27 bypasses the last MLP.
- Fixed operands, α = 1, both formats initially correct. D → W 154/208 and 137/204, W → D 104/208 and 108/204. Matched noise zero. Templates screened for native accuracy.
- E2 · Live deletion loses 13/9 ADD. Clean y23 restores all. Rank 6 rescues 5/4, rotated labels zero. Keeping q only at 0–11 gives 34/36 each.
- E3 · SUB stays 32/32 despite Δ log P −.169/−.143 vs ADD −.446/−.444. Larger initial margins and smaller losses both matter.
- Q · 20→27, seven wrong `1` predictions fixed, no losses. h20 U .05777→.12918. Value-only fixes the same seven. Gate-only fixes one.
- Q · 0–7 fixes six. 8–15 fixes seven but swaps 5−1 for 7−2. Operator-only fixes six in W13-A. Operands alone give 17/32.
- T4 · CERTIFIED_BEDROCK for finite steering, y23 rescue, early-band sensitivity, hidden SUB losses and Q’s value-only replay.
- FALSE_BEDROCK_SUSPECT for either isolated component explaining spoken SUB, complete Rank-6 mediation, SUB immunity or one exact Q band.
- OPEN_BOUNDARY for unique magnitude coding, natural mediation and the joint operator × layer × value path.
