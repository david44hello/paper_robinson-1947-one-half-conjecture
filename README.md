# Robinson's (1947) one-half conjecture is true

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Version:** v6  
**Permanent record:** https://mathpreprints.org/RMRMZ.UMGKY  
**Preprint (Zenodo, v6):** https://doi.org/10.5281/zenodo.25772404  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.23953159  
**Preprint (Hexagon):** https://hexagonmath.org/2612.06575

- **Expanded companion (with further results):** https://doi.org/10.5281/zenodo.23953148

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_robinson-1947-one-half-conjecture/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32). 117 of 153 checked statements are proved unconditionally (Lemmas 2.1, 2.3, 4.2, 4.3, 4.7, 5.3, 5.4, 7.2, and 8.1, Propositions 2.5 and 5.2, for given Grunsky coefficients Lemmas 3.1 and 6.3 and Proposition 5.1, Corollary 5.5, Remark 5.6, Parts i and iv of Lemma 4.4, Parts i and ii of Lemma 4.5, Part i of Proposition 7.5, and single proof steps, among them the last steps of Propositions 6.1 and 7.1 from bounds of the second group), and 36 (Theorems 1.1 and 1.2, Propositions 2.4, 4.1, 6.1, and 7.1, Lemmas 2.2, 4.6, 7.3, 7.4, and 7.6, the other parts of Lemmas 4.4 and 4.5 and of Proposition 7.5, Remark 8.2, and single proof steps) are proved from six cited theorems, namely the argument principle and the Jordan curve theorem, de Branges' theorem, the area theorem, Grunsky's inequality, and the expansion of functions of two variables into power series, and from fourteen bounds that the programs of this paper enclose, for Lemmas 4.8, 6.2, 6.4, and 7.6, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Lemmas 4.8, 6.2, and 6.4 are not formalized as stated. Theorem numbers as in version 6 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_robinson-1947-one-half-conjecture/

## Repository Contents

- [`paper/`](paper/) — the preprint `Goel_Robinson_one_half_conjecture_v6.pdf` (26 pages) and its LaTeX source (`Goel_Robinson_one_half_conjecture_v6.tex`, sections, figures, and bibliography).
- [`lean/`](lean/) — Lean 4 formalization of Theorems 1.1 and 1.2 and the other claims of the paper (74 files, preserved byte-identically from tag `v3.04`).
- [`robinson-1947-one-half-conjecture/`](robinson-1947-one-half-conjecture/) — programs, data, and `MANIFEST.sha256` for the paper's computer-checked inequalities (75 files, preserved byte-identically from tag `v3.04`).
- [`timestamps/`](timestamps/) — cryptographic timestamp proofs (`RFC 3161` + `OpenTimestamps`).

## Rights

- **Manuscript (`paper/Goel_Robinson_one_half_conjecture_v6.pdf` and LaTeX source in `paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Repository code and Lean 4 formalization (`lean/`, `robinson-1947-one-half-conjecture/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3.05`** — [`timestamps/v3.05/TIMESTAMP_PROOF.md`](timestamps/v3.05/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3.05/SHA256SUMS.txt`](timestamps/v3.05/SHA256SUMS.txt) (152 files: PDF, source archive, lean/, supplemental files) | RFC 3161 (DigiCert): `2026-12-21 00:58:03 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980999** (`2026-12-21 01:15:04 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:21:12 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-23 04:21 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 22:18:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982218** (`2026-12-29 22:41:59 UTC`)
- **`v6`** — [`timestamps/v6/TIMESTAMP_PROOF.md`](timestamps/v6/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v6/SHA256SUMS.txt`](timestamps/v6/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 23:32:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982224** (`2026-12-30 00:04:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
