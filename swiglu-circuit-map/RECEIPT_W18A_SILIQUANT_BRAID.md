# W18-A receipt — PARTIAL, E1 only
- E2/E3 and full W18-A: **NOT RUN**; KL/PPL/arithmetic accuracy unavailable; H2/H3 `OPEN_BOUNDARY`.
- E1 Base wins t=0,.25,.5,.75,1: **63,53,46,38,30**; shared **30**, interior losses **0**.
- E1 Instruct wins: **75,70,67,58,48**; shared **48**, interior losses **0**.
- Interior-only winners Base **none**, Instruct **55** (predicted candidate); outside candidates **0/0**; win-loss-win **0/0**.
- T4 H1: `CERTIFIED_BEDROCK` for sampled interval properties; no-interior-win claim `FALSE_BEDROCK_SUSPECT` for Instruct.
- T4 H2/H3: `OPEN_BOUNDARY` (unmeasured; no quantization claim made).
- Partial E1 3× R4 `-I -B`, `-I -O -B`, `-I -B -W error`: **e8cb67bd5b192059ecd093394eb1e71f0b02a863f723aa18d02a2a97a3bc4e8c** each.
- Partial E1 AST bare asserts **0**; guarded log completion seconds **35.580 / 35.606 / 32.355**; full-suite runtime unmeasured.
