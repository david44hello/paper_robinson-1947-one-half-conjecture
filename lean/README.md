# Lean 4 formalization: Robinson's (1947) one-half conjecture is true

This folder proves Theorems 1.1 and 1.2 of the paper from the two parts of Lemma 7.6 of the paper, which are checked by computer outside Lean.

- **Computer checks of the paper, named hypotheses:** `Check_7_6_i` and `Check_7_6_ii` (Lemma 7.6). Lean has not computed them. [COMPUTER_CHECKS.md](COMPUTER_CHECKS.md) names the programs and lists their results.
- **Without any hypothesis:** Propositions 4.1 and 6.1, Remark 8.2, the sharpness in Theorem 1.1, and in the library the area theorem, the strong Grunsky inequality and Lemma 4.8, whose 256 cells Lean's kernel computes.

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the six compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
