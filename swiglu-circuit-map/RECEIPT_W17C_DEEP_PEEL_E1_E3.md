# W17-C · Deep peel receipt
Scope: B/I Qwen2.5 1.5B; 150 directed swaps/model, 25 prompts/model; saved FP32 forwards and numerical SVDs.
R4 modes: `-I -B` / `-I -O -B` / `-I -B -W error`; corresponding outputs byte-identical, nine ledger checks pass.
`analysis*.json` SHA-256 (all three): `f37a8e5ef27763944481f94db9bb9f58584fc20217836ab964cda911dce5d51a`.
`verification*.json` SHA-256 (all three): `3b0ba7f5d7d8e62c9f3207d1d971e172558a81bf50ded505376221e634c22d18`.
`peel9*.json` SHA-256 (all three): `a2afb04076a3a9509291571bb111e6ae8e9e1d87c2610f88a288cfcfaadf1486`.
AST audit: 0 `assert` statements in each of `analyze_w16a_microstructure.py` and `audit_peel9_snapshot.py`.
Full wins B/I 30/48; equal-norm parallel 70/93; equal-norm complement 0/0.
Value27 frozen/live wins 63→30 / 75→48; all 33+27=60 lost wins return to original spoken answer; 0 new target wins.
MLP26 freeze wins 1/3; Gate26 freeze wins 2/5; clean-attention-output freeze wins 33/52.
Synthetic route gap already present at clean residual input: 98.93%/98.37%.
T4 `CERTIFIED_BEDROCK`: scoped Value27 return counts, MLP26 replacement effect, Gate/Value Hessian identity.
T4 `FALSE_BEDROCK_SUSPECT`: norm-only account, fixed Gate sign, isolated natural routing inference, curvature-only explanation.
T4 `OPEN_BOUNDARY`: unique circuit, exact intermediate Jacobian, training cause, and proposed SiliQuant/SiliGlimmer gains.
[Bedrock sieve and hypotheses](SOP27_WHY_PEEL_W17C_E1_E3_BEDROCK.md) · [Report](REPORT_W17C_DEEP_PEEL_E1_E3_PUZZLE_ARTWORK.md) · [R4 ledger](w17c_peel8_deep_theory/R4.sha256) · [Peel 9](w17c_peel8_deep_theory/peel9.json)
