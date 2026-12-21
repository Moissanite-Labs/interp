# W17-A receipt
Scope: B/I/Q Qwen2.5, h23/h20; n=150 ordered swaps from 25 prompts; prefix KV native; unrestricted argmax.
E1 full→Value27-frozen B/I 30→63 / 48→75; target/original actual logit Δ full−frozen B -0.8655244573/+1.3932893626, I -1.3399678675/+1.1217728551.
E1 raw mean word/digit Δ B -1.1321729725/-1.7162926552, I -1.3963069444/-1.6054833378; entropy full/frozen B 0.5961664581/0.7928945541, I 0.4739369329/0.5105127462.
E2 static k=1/4/16/64/256/1024/all B 30/30/30/33/33/50/63; I 48/48/47/51/48/64/75.
E2 per-case oracle k=1/4/16/64/256/1024/all B 51/66/72/74/77/84/63; I 71/79/83/85/93/94/75.
E2 random k64 seeds 0/1/2 B 30/30/30, I 47/48/48; static-64 localization unsupported; unique distributed mechanism open.
E3 reverse full→Value27 B 111→122, I 104→116; direction-symmetric increase supported for these tasks.
E3 clean D ADD native/mean-value/zero-MLP/zero-static64 B 34/36/36/34, I 35/36/36/35; D SUB and W ADD/SUB remain 32/36/32 respectively.
E3 counterbalanced final-value effects vary by template and panel; exact schedule counts are in the report.
E4 Q (24L, same family), forward/reverse: full 3/119; attn all 3/117; gate all 0/89; value all 12/111; MLP22 1/104; Value23 9/127.
R4 3/3 byte-identical SHA-256 65c5b60a808a13ab908ba4ad3094098fa4627c5d5c1077e7b856a67b37c0db29; 0 bare asserts.
T4 E1 retention mean SUPPORTED; uniform digit bias and norm-increase FALSE_BEDROCK_SUSPECT.
T4 E2 static top64 FALSE_BEDROCK_SUSPECT; unique distributed circuit OPEN_BOUNDARY.
T4 E3 tested symmetry CERTIFIED_BEDROCK; universal symmetry OPEN_BOUNDARY.
T4 E4 Q scoped motif SUPPORTED; family generalization and isolated gate OPEN_BOUNDARY.
