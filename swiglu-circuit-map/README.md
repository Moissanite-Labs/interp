# SwiGLU circuit map: Peels 7–9 and four-corner theory

Finite-panel studies of Qwen2.5 arithmetic interventions and quantization geometry. These are research artifacts, not a general circuit-identification or quantization performance guarantee. The studies use offline CPU inference with pinned checkpoints; B/I refer to 1.5B base/instruct and Q to the related 0.5B base checkpoint. The 150 directed swaps per B/I model derive from 25 prompts, not independent examples.

| Study | Report | Receipt | Scope |
| --- | --- | --- | --- |
| W14-A / Peel 7 | [Report](SOP27_WHY_PEEL_W14A_UNEMBED_SCALPEL_AND_Q_INVERSION.md) | [Receipt](RECEIPT_W14A.md) | Readout projection, rescue, and Q value intervention |
| W14-C | [Report](SOP27_WHY_PEEL_W14C_RELU2_GAUGE_AND_WHITENING.md) | [Receipt](RECEIPT_W14C.md) | ReLU²/SwiGLU gauges, sign, whitening |
| W16-A / Peel 8 | [Report](SOP27_WHY_PEEL_W16A_SUPERADDITIVE_SYNERGY_PEEL8.md) | [Receipt](RECEIPT_W16A_PEEL8.md) | Energy-matched controls and layer-26 interventions |
| W17-A / Peel 9 | [Report](SOP27_WHY_PEEL_W17A_VALUE27_BRAKE_PEEL9.md) | [Receipt](RECEIPT_W17A_PEEL9.md) | Value27 freezes and Q scoped motif |
| W17-C / four-corner | [Report](REPORT_W17C_DEEP_PEEL_E1_E3_PUZZLE_ARTWORK.md), [sieve](SOP27_WHY_PEEL_W17C_E1_E3_BEDROCK.md) | [Receipt](RECEIPT_W17C_DEEP_PEEL_E1_E3.md) | Gate/Value contrasts, segment geometry and routing controls |
| W18-A / interval E1 | [Report](SOP27_WHY_PEEL_W18A_SILIQUANT_GATE_VALUE_BRAID.md) | [Receipt](RECEIPT_W18A_SILIQUANT_BRAID.md) | Five-point Value27 affine segment; partial E1 only |
| W17-B / ChainSearch | [Report](REPORT_W17B_ARXIV_2610_25464.md), [sieve](SOP27_WHY_PEEL_W17B_ARXIV_2610_25464.md) | [Receipt](RECEIPT_W17B_ARXIV_2610_25464.md) | Exact multiset reachability and intervention-design bridge |

## Recorded three-run SHA-256s

These are hashes of prior **output JSON**, not hashes of the packaged scripts. The original receipts report byte equality across three runs; W17-A's normal baseline interpreter flags were not recorded, while the other two runs used `-I -O -B` and `-I -B -W error`. No replay is claimed in this packaging change. W17-C's [manifest](w17c_peel8_deep_theory/R4.sha256) records nine output filenames; those JSON files are external and are not shipped here.

| Study / output | SHA-256 |
| --- | --- |
| W14-A | `12c9bd8e2edaa6687cfbfdd60728a13769da7f817e53a352be2ddec09776892e` |
| W14-C | `6916e84ba364daf516eb15aba8e2166e317fb722f27dced3a4d8991d8da2ae39` |
| W16-A | `017245b214d61e5a5a3767b9721b9b405253d564f378657177239b2708794f19` |
| W17-A | `65c5b60a808a13ab908ba4ad3094098fa4627c5d5c1077e7b856a67b37c0db29` |
| W18-A E1 | `e8cb67bd5b192059ecd093394eb1e71f0b02a863f723aa18d02a2a97a3bc4e8c` |
| W17-B exact check | `b08ae425d85c6c316fdfc81665627012c1fd51f229b77cb9b369f45fda0548b6` |
| W17-C analysis | `f37a8e5ef27763944481f94db9bb9f58584fc20217836ab964cda911dce5d51a` |
| W17-C verification | `3b0ba7f5d7d8e62c9f3207d1d971e172558a81bf50ded505376221e634c22d18` |
| W17-C peel9 audit | `a2afb04076a3a9509291571bb111e6ae8e9e1d87c2610f88a288cfcfaadf1486` |

## Reproduction and prerequisites

The scripts are preserved byte-for-byte, including their integrity checks and campaign-relative layout. This repository does **not** contain the earlier W8–W13 script chain, pinned JSON inputs and saved snapshots, Python environment, resource guard, or model weights. They must be supplied separately in an existing campaign tree. The inherited W8 code uses its own checkpoint paths under the user's Hugging Face cache; set up the pinned models and paths described in the reports. Some links in the original reports and receipts point to those external campaign artifacts. Without them the scripts fail at their integrity checks; the table above is not a substitute for the data.

In a disposable copy of the complete campaign tree, verify that the packaged scripts match those there before running (do not overwrite a live campaign: the probes write result files):

```sh
export EXPEDITION_DIR=/path/to/disposable-campaign-copy
export PACKAGE_DIR=/path/to/transverse-interp/swiglu-circuit-map
for f in "$PACKAGE_DIR"/scripts/*.py "$PACKAGE_DIR"/w17c_peel8_deep_theory/*.py; do
  case "$f" in */scripts/*) rel="scripts/${f##*/}" ;; *) rel="w17c_peel8_deep_theory/${f##*/}" ;; esac
  cmp "$f" "$EXPEDITION_DIR/$rel" || exit 1
done
cd "$EXPEDITION_DIR"
export CUDA_VISIBLE_DEVICES='' HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
# Run each probe in each mode; copy each result before the next run overwrites it.
python3 -I -B scripts/probe_w14a_unembed_scalpel_and_q_inversion.py
python3 -I -O -B scripts/probe_w14a_unembed_scalpel_and_q_inversion.py
python3 -I -B -W error scripts/probe_w14a_unembed_scalpel_and_q_inversion.py
# Repeat for the W14-C, W16-A and W17-A scripts in scripts/.
python3 -I -B w17c_peel8_deep_theory/analyze_w16a_microstructure.py > /tmp/w17c-analysis.json
python3 -I -B w17c_peel8_deep_theory/audit_peel9_snapshot.py > /tmp/w17c-peel9.json
sha256sum /tmp/w17c-analysis.json /tmp/w17c-peel9.json
```

Use the original reports for per-study CPU affinity, memory guards, full mode commands and input pins. Matching floating-point hashes can depend on the original software and hardware environment. The W17-C verification output also requires the earlier verifier and saved snapshots from the campaign, which are not included here.

## Law-4 boundaries

Value27 freezing increased target wins in the tested B/I panels, but static top-64 localization failed and a unique circuit remains open. The synthetic route comparison does not isolate natural routing: 98.93%/98.37% of its final gap already appears at clean residual input. The joint raw and gain-weighted row rank of 60 motivates a calibration test, not a demonstrated improvement. Generalization across families, training causes, full-model PTQ gains and exact intermediate Jacobians remain open; the studies' numerical and intervention scope is given in the reports.

## W18-A E1 and W17-B exact check

The stored [W18-A JSON](w18a_results.json) records Base wins 63→53→46→38→30 and Instruct 75→70→67→58→48 at t=0,.25,.5,.75,1. All 30 Base and 48 Instruct endpoint-shared wins persist inside; Instruct index 55 is an interior-only winner in the ten predicted candidates, and none falls outside the candidate sets. These are floating-point observations on five points, not a proof over the entire interval. E2/E3 quantization and calibration were not run. The stored JSON matches the prior three-run hash; model inference was not repeated for this packaging update. Reproduction uses the complete campaign prerequisites above, including external W16-A output and W17-C analysis, and the [W18-A script](scripts/probe_w18a_siliquant_gate_value_braid.py).

The [ChainSearch verifier](w17b_arxiv_2610_25464/check_exact.py) uses only the Python standard library. Its witness check was corrected for the listed state while preserving the historical output bytes and hash. Run from the repository root in all three modes, redirecting each output separately for hashing:

```sh
python3 -I -B swiglu-circuit-map/w17b_arxiv_2610_25464/check_exact.py
python3 -I -O -B swiglu-circuit-map/w17b_arxiv_2610_25464/check_exact.py
python3 -I -B -W error swiglu-circuit-map/w17b_arxiv_2610_25464/check_exact.py
```

The 2,459-state exhaustion verifies 425 is unreachable from `[3,10,10,50,81]`; from `[3,6,10,75,500]`, `500−75=425` is a direct witness. The historical output also prints `10*50=500` as an illustrative preceding calculation; 50 is absent from that listed state, so this is not a valid step from it. The exact count 30,965,760 counts raw constructions before deduplication and legality filtering. The bridge to E1/E3 concerns experimental design and interpretation, not a transfer of a theorem or a replication of the paper's model-steering results.
