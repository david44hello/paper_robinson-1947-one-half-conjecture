# The computer checks of the paper

Lemma 7.6 of the paper is checked by computer and not proved in Lean. The compared theorems have its two parts as the hypotheses `Check_7_6_i` and `Check_7_6_ii`. This page names the programs and lists their results. Nothing on this page is a Lean proof.

**Programs, data and the outputs of the first run (November 2026):** the folder [`robinson-1947-one-half-conjecture`](https://github.com/david44hello/paper_robinson-1947-one-half-conjecture/tree/v3.04/robinson-1947-one-half-conjecture) of the paper's repository, tag v3.04. Its script `reproduce.sh` runs every check, `reproduce.sh --band 90-95` one band. The paths below are inside that folder.

**Second run:** December 23, 2026, with the unchanged programs of that tag, on Linux with an Intel Xeon Platinum 8168. Python 3.14.4, python-flint 0.9.0 with FLINT 3.6.0, which contains Arb. The integrity check of the 71 files passed before each run.

| Lemma | What is checked | Output of the first run | Second run | Seconds |
| --- | --- | --- | --- | --- |
| Lemma 7.6 (i) | $\Phi_F>0$ for 50.3° ≤ θ ≤ 55° | `middle/results/HOLQ_JOINT_50p30_55_Arb001.json` | passed | 2106 |
| Lemma 7.6 (i) | $\Phi_F>0$ for 55° ≤ θ ≤ 60° | `middle/results/HOLQ_JOINT_55_60_Arb001.json` | passed | 2516 |
| Lemma 7.6 (i) | $\Phi_F>0$ for 60° ≤ θ ≤ 70° | `middle/results/HOLQ_JOINT_60_70_Arb001.json` | passed | 2493 |
| Lemma 7.6 (i) | $\Phi_F>0$ for 70° ≤ θ ≤ 80° | `middle/results/HOLQ_JOINT_70_80_Arb001.json` | passed | 3405 |
| Lemma 7.6 (i) | $\Phi_F>0$ for 80° ≤ θ ≤ 90° | `middle/results/HOLQ_JOINT_80_90_Arb001.json` | passed | 3557 |
| Lemma 7.6 (ii) | $\Phi_{\mathrm{rel}}>0$ for 90° ≤ θ ≤ 95° | `middle/results/HOLQ_90_95_Arb001.json` | passed | 232 |
| Lemma 7.6 (ii) | $\Phi_{\mathrm{rel}}>0$ for 95° ≤ θ ≤ 100° | `middle/results/HOLQ_95_100_Arb001.json` | passed | 202 |
| Lemma 7.6 (ii) | $\Phi_{\mathrm{rel}}>0$ for 100° ≤ θ ≤ 105° | `middle/results/HOLQ_100_105_Arb002.json` | passed | 175 |
| Lemma 7.6 (ii) | $\Phi_{\mathrm{rel}}>0$ for 105° ≤ θ ≤ 115° | `middle/results/HOLQ_105_115_Arb001.json` | passed | 366 |
| Lemma 7.6 (ii) | $\Phi_{\mathrm{rel}}>0$ for 115° ≤ θ ≤ 125° | `middle/results/HOLQ_115_125_Arb001.json` | passed | 455 |
| Lemma 7.6 (ii) | $\Phi_{\mathrm{rel}}>0$ for 125° ≤ θ ≤ 135° | `middle/results/HOLQ_125_135_Arb001.json` | passed | 406 |

Lemma 7.6 (i) uses the program `middle/programB/holq_support_tree_arb.py`, Lemma 7.6 (ii) the program `middle/programB/holq_peer_tree_arb.py`, both with 128 bits of precision. Each reads a subdivision of the box as data, checks that the pieces cover the box, and computes a positive lower bound on every piece.

The other steps that the paper checks with programs (Lemmas 4.3, 4.5, 4.8, 6.2 and 6.4) are proved in Lean and need no run.

The library proves that the five bands of part (i) and the six bands of part (ii) give Lemma 7.6 (`check_7_6_i_of_bands` and `check_7_6_ii_of_bands` in `Robinson/ComputerChecked.lean`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
