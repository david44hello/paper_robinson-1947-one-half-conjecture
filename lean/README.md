<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given cited theorems from the literature and named external computer checks (both listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_robinson-1947-one-half-conjecture/
<!-- LIVE-LINKS-END -->

# Robinson's (1947) one-half conjecture is true — Lean 4 formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_robinson-1947-one-half-conjecture).

## How to verify

Install Git, Lean (https://lean-lang.org/install/) and Python 3, then run:

```bash
git clone --branch v3.04 --single-branch https://github.com/david44hello/paper_robinson-1947-one-half-conjecture.git
cd paper_robinson-1947-one-half-conjecture/lean
./check.sh
```

Near the end it prints:

```
AUDIT: rows 153, PROVED 117, PROVED GIVEN 36, not proved yet 0, FAIL 0
FINAL GATE PASS: placeholders only as whole bodies of the 0 listed rows; statuses match the list.
```

The proof takes as given the computer-checked Lemmas 4.8, 6.2, 6.4 and 7.6 (14 computer checks) and
6 published theorems that Lean's library lacks: the argument principle, the Jordan curve theorem,
de Branges' theorem, the area theorem, the strong Grunsky inequality, and the power series of a
holomorphic function on the bidisc. [AUDIT.md](AUDIT.md) names them, claim by claim, and
[AUDIT_NOTES.md](AUDIT_NOTES.md) states each with its source.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
