# Cryptographic Timestamp Proof — paper_robinson-1947-one-half-conjecture (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_robinson-1947-one-half-conjecture (v4)`
- **Proof Package Generated:** `2026-12-23 04:21:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f6b6310d8a393f157ea99af63c8a2f7da2d21f3142a3cb274c9aedae3f572fc0`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:21:12 UTC** (signed by DigiCert, serial `0xEE4F5CD3A5A63F0752730604E815DF86`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:21 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Robinson_one_half_conjecture_v4_frozen.pdf` | 673,333 | `1b60243a5e128b6d0767eb5a3c38b108f5dc3d2ca965d2f0a9f23f2582d4f0ac` |
| `Goel_Robinson_one_half_conjecture_v4.tex` | 5,675 | `10dfe7441e56049f2d0002399c7663dc8b39a82200d5a9a8ac667995457a8e9c` |
| `Goel_Robinson_one_half_conjecture_v4_source.zip` | 107,439 | `980018dafebf720eb35cc6250c01a08d6534deb1770bb0852f4bbf520692a599` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f6b6310d8a393f157ea99af63c8a2f7da2d21f3142a3cb274c9aedae3f572fc0`) at **`2026-12-23 04:21:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Robinson_one_half_conjecture_v4_frozen.pdf.tsr` certifies `Goel_Robinson_one_half_conjecture_v4_frozen.pdf` (SHA-256 `1b60243a5e128b6d0767eb5a3c38b108f5dc3d2ca965d2f0a9f23f2582d4f0ac`) at **`2026-12-23 04:21:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f6b6310d8a393f157ea99af63c8a2f7da2d21f3142a3cb274c9aedae3f572fc0`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Robinson_one_half_conjecture_v4_frozen.pdf.ots` certifies `Goel_Robinson_one_half_conjecture_v4_frozen.pdf` (SHA-256 `1b60243a5e128b6d0767eb5a3c38b108f5dc3d2ca965d2f0a9f23f2582d4f0ac`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551577
- **GitHub:** https://github.com/david44hello/paper_robinson-1947-one-half-conjecture/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551577`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_robinson-1947-one-half-conjecture/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_robinson-1947-one-half-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_robinson-1947-one-half-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Robinson_one_half_conjecture_v4_frozen.pdf` and `Goel_Robinson_one_half_conjecture_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
