# Cryptographic Timestamp Proof — paper_robinson-1947-one-half-conjecture (v6)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_robinson-1947-one-half-conjecture (v6)`
- **Proof Package Generated:** `2026-12-29 23:32:08 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `7416607dccc3fa7ea092acfecd0f3d0804fe051477356deb024cb17b567f9600`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-29 23:32:07 UTC** (signed by DigiCert, serial `0x02F1F5EB8919BB3F7AF5F51E62E2798F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-29 23:32 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Robinson_one_half_conjecture_v6.pdf` | 695,913 | `a531b5a9d7dcf24c99c5b8d22945d4d4d947b5a8695b71bca9e0de0020693920` |
| `Goel_Robinson_one_half_conjecture_v6.tex` | 5,165 | `7d313eb060947d6816e34af43d173cab928503af4c4a1eab9a3f184a0cf792ab` |
| `Goel_Robinson_one_half_conjecture_v6_source.zip` | 107,142 | `df9efad70b002069810eda0b9434999daa90207ae19fe73703030d6ea133292f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `7416607dccc3fa7ea092acfecd0f3d0804fe051477356deb024cb17b567f9600`) at **`2026-12-29 23:32:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Robinson_one_half_conjecture_v6.pdf.tsr` certifies `Goel_Robinson_one_half_conjecture_v6.pdf` (SHA-256 `a531b5a9d7dcf24c99c5b8d22945d4d4d947b5a8695b71bca9e0de0020693920`) at **`2026-12-29 23:32:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `7416607dccc3fa7ea092acfecd0f3d0804fe051477356deb024cb17b567f9600`) — **Pending Bitcoin confirmation — submitted 2026-12-29 23:32 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Robinson_one_half_conjecture_v6.pdf.ots` certifies `Goel_Robinson_one_half_conjecture_v6.pdf` (SHA-256 `a531b5a9d7dcf24c99c5b8d22945d4d4d947b5a8695b71bca9e0de0020693920`) — **Pending Bitcoin confirmation — submitted 2026-12-29 23:32 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25772404
- **GitHub:** https://github.com/david44hello/paper_robinson-1947-one-half-conjecture/tree/v6
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25772404`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_robinson-1947-one-half-conjecture/tree/v6`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_robinson-1947-one-half-conjecture`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Robinson_one_half_conjecture_v6.pdf` and `Goel_Robinson_one_half_conjecture_v6.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
