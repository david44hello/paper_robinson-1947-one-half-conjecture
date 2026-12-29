# Kernel axiom audit

Lean reported dependencies for 25 distinct declarations in 25 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Robinson.Cells.lemma_4_8` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.Paper.lem_4_4_ii` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.Paper.lem_5_3` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.Paper.lem_8_1` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.Paper.prop_7_5_i` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.Paper.rem_5_6` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.PlaneDegree.area_theorem` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.PlaneDegree.strong_grunsky_inequality` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.Proofs.lem_6_2_proved` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.Proofs.lem_6_4_proved` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.check_7_6_i_of_bands` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.check_7_6_ii_of_bands` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.corollary_5_5` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.grunsky_data` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.lemma_7_3` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.lemma_7_4` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.proposition_4_1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.proposition_5_1` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.proposition_5_2` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.proposition_6_1` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.proposition_7_1` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.proposition_7_5_ii` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.remark_8_2` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Robinson.theorem_1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
