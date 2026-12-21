# Robinson's (1947) one-half conjecture is true

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Preprint

- **Focused edition (`v3.05`, 27 pages):** [Goel_Robinson_one_half_conjecture_v3.05.pdf](paper/Goel_Robinson_one_half_conjecture_v3.05.pdf) · [Goel_Robinson_one_half_conjecture_v3.05.tex](paper/Goel_Robinson_one_half_conjecture_v3.05.tex)
- **Focused edition Zenodo DOI (latest concept):** https://doi.org/10.5281/zenodo.23953159 (`v3.05`: https://doi.org/10.5281/zenodo.25467382)
- **Expanded companion (with further results):** https://doi.org/10.5281/zenodo.23953148
- **Timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_robinson-1947-one-half-conjecture/tree/main/timestamps)

## Lean 4 Verification

These results are verified in Lean 4 given the stated hypotheses described below, checked with `lake comparator` using `nanoda` 0.4.32 (153 selected statements on tag `v3.04`: [`lean/`](https://github.com/david44hello/paper_robinson-1947-one-half-conjecture/tree/v3.04/lean)):

- Of `153` checked statements (covering Theorem 1.1 on closed half-disc injectivity and sharpness and Theorem 1.2 on strict positivity), `117` are proved outright in Lean 4 using only Lean's three standard axioms (zero custom axioms).
- The remaining `36` follow from explicit external hypotheses consisting of six cited classical theorems (the argument principle, the Jordan curve theorem, de Branges' theorem, the area theorem, Grunsky's inequality, and bidisc power-series bounds; Theorem 1.2 uses the latter four while Theorem 1.1 adds the first two) together with fourteen computer-checked numerical bounds covering Lemmas 4.8, 6.2, 6.4, and 7.6 (archived in [`robinson-1947-one-half-conjecture/`](robinson-1947-one-half-conjecture/) and verified outside Lean).
- On tag `v3.04`, the standalone `lake comparator` check using `nanoda` 0.4.32 covers all `153` selected statements from the archived comparison roster.

## Repository Contents

- [`paper/`](paper/) — Focused edition `v3.05` manuscript PDF (`Goel_Robinson_one_half_conjecture_v3.05.pdf`, 27 pages) and complete LaTeX source (`Goel_Robinson_one_half_conjecture_v3.05.tex`, sections, figures, and bibliography).
- [`lean/`](lean/) — Lean 4 formalization of Theorems 1.1 and 1.2 and the other claims of the paper (74 files, preserved byte-identically from tag `v3.04`).
- [`robinson-1947-one-half-conjecture/`](robinson-1947-one-half-conjecture/) — programs, data, and `MANIFEST.sha256` for the paper's computer-checked inequalities (75 files, preserved byte-identically from tag `v3.04`).
- [`timestamps/`](timestamps/) — cryptographic timestamp proofs (`RFC 3161` + `OpenTimestamps`).

## Rights

- **Manuscript (`paper/Goel_Robinson_one_half_conjecture_v3.05.pdf` and LaTeX source in `paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Repository code and Lean 4 formalization (`lean/`, `robinson-1947-one-half-conjecture/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3.05`** — [`timestamps/v3.05/TIMESTAMP_PROOF.md`](timestamps/v3.05/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3.05/SHA256SUMS.txt`](timestamps/v3.05/SHA256SUMS.txt) (152 files: PDF, source archive, lean/, supplemental files) | RFC 3161 (DigiCert): `2026-12-21 00:58:03 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980999** (`2026-12-21 01:15:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
