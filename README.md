# Robinson's (1947) one-half conjecture is true

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Version:** v5  
**Permanent record:** https://mathpreprints.org/RMRMZ.UMGKY  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25770738  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.23953159  
**Preprint (Hexagon):** https://hexagonmath.org/2612.06575

- **Expanded companion (with further results):** https://doi.org/10.5281/zenodo.23953148

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_robinson-1947-one-half-conjecture/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32). 3 of 6 checked statements are proved unconditionally (Propositions 4.1 and 6.1 and the two explicit bounds in Remark 8.2), and 3 (Theorems 1.1 and 1.2 and Proposition 7.1) are proved from the two parts of Lemma 7.6, which the programs of this paper check, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The sharpness in Theorem 1.1 needs neither part. The area theorem, Grunsky's inequality and Lemmas 4.3, 4.5, 4.8, 6.2 and 6.4 are proved in Lean as well. De Branges' theorem, which Lemma 4.4(ii) takes as given there, is not proved in Lean and not needed for the six statements, because one of the two lower bounds in Lemma 4.6 is enough. Lemmas 2.2, 4.6 and 7.6, Proposition 2.4 and the comparison with earlier results in Section 1 are not formalized as stated. Theorem numbers as in version 5 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_robinson-1947-one-half-conjecture/

## Repository Contents

- [`paper/`](paper/) — the preprint `Goel_Robinson_one_half_conjecture_v5.pdf` (28 pages) and its LaTeX source (`Goel_Robinson_one_half_conjecture_v5.tex`, sections, figures, and bibliography).
- [`lean/`](lean/) — Lean 4 proofs of this version, new since version 4 (97 files), with their own guide `lean/README.md` and the script `lean/scripts/check.sh`. The older Lean files stay at tag `v3.04`.
- [`robinson-1947-one-half-conjecture/`](robinson-1947-one-half-conjecture/) — programs, data, and `MANIFEST.sha256` for the paper's computer-checked inequalities (75 files, preserved byte-identically from tag `v3.04`). The folder `far/` belongs to the earlier proofs of Lemmas 6.2 and 6.4, which version 5 replaces by proofs by hand.
- [`timestamps/`](timestamps/) — cryptographic timestamp proofs (`RFC 3161` + `OpenTimestamps`).

## Rights

- **Manuscript (`paper/Goel_Robinson_one_half_conjecture_v5.pdf` and LaTeX source in `paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Repository code and Lean 4 formalization (`lean/`, `robinson-1947-one-half-conjecture/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3.05`** — [`timestamps/v3.05/TIMESTAMP_PROOF.md`](timestamps/v3.05/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3.05/SHA256SUMS.txt`](timestamps/v3.05/SHA256SUMS.txt) (152 files: PDF, source archive, lean/, supplemental files) | RFC 3161 (DigiCert): `2026-12-21 00:58:03 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980999** (`2026-12-21 01:15:04 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:21:12 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-23 04:21 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 22:18:10 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 22:18 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
