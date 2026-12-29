# Cryptographic Timestamp Proof — paper_robinson-1947-one-half-conjecture (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_robinson-1947-one-half-conjecture (v5)`
- **Proof Package Generated:** `2026-12-29 22:18:11 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `cba6930d387b1cce7fb83625719e3588fb6317c2b1900403a295a3e4764c12fc`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-29 22:18:10 UTC** (signed by DigiCert, serial `0x2616378508E9C9C82DBB087C7D5B87D4`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-29 22:18 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Robinson_one_half_conjecture_v5.pdf` | 709,386 | `5bc76f48aa1a024e493c7c310573808c6dce63e3bdaf51bbf98156530b28f8fa` |
| `Goel_Robinson_one_half_conjecture_v5.tex` | 5,978 | `941cba9437ed497151c41ca705b93fdd1adc51f3b1233f8c2b384d377d6cd811` |
| `Goel_Robinson_one_half_conjecture_v5_source.zip` | 108,884 | `944a40346efed38aa27484625695dd7da8f87bfe020785d055e3be57a0f3fc58` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `cba6930d387b1cce7fb83625719e3588fb6317c2b1900403a295a3e4764c12fc`) at **`2026-12-29 22:18:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Robinson_one_half_conjecture_v5.pdf.tsr` certifies `Goel_Robinson_one_half_conjecture_v5.pdf` (SHA-256 `5bc76f48aa1a024e493c7c310573808c6dce63e3bdaf51bbf98156530b28f8fa`) at **`2026-12-29 22:18:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `cba6930d387b1cce7fb83625719e3588fb6317c2b1900403a295a3e4764c12fc`) — **Pending Bitcoin confirmation — submitted 2026-12-29 22:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Robinson_one_half_conjecture_v5.pdf.ots` certifies `Goel_Robinson_one_half_conjecture_v5.pdf` (SHA-256 `5bc76f48aa1a024e493c7c310573808c6dce63e3bdaf51bbf98156530b28f8fa`) — **Pending Bitcoin confirmation — submitted 2026-12-29 22:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25770738
- **GitHub:** https://github.com/david44hello/paper_robinson-1947-one-half-conjecture/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25770738`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_robinson-1947-one-half-conjecture/tree/v5`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_robinson-1947-one-half-conjecture`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Robinson_one_half_conjecture_v5.pdf` and `Goel_Robinson_one_half_conjecture_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
