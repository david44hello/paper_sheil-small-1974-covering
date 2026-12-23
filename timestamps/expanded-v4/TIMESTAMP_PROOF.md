# Cryptographic Timestamp Proof — paper_sheil-small-1974-covering (expanded-v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_sheil-small-1974-covering (expanded-v4)`
- **Proof Package Generated:** `2026-12-23 15:08:16 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5d2776013db445603bbc3d66c7533f470b8b811469d2dba2db43af9518ea0083`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:08:15 UTC** (signed by DigiCert, serial `0xCD5FC6A8877EE72993DA35E6D57C1D64`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 15:08 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Sheil-Small_covering_problem_expanded_v4.pdf` | 440,328 | `f1f5a43b1e7ebae537ba270a1860031d3e7ed828c9b7cc29c5f95fdd47e6feb7` |
| `Goel_Sheil-Small_covering_problem_expanded_v4_source.zip` | 20,078 | `976a5c1ecee779b10ae3b6af56b1a554fcfb5095993a30caab650b90c12ca022` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5d2776013db445603bbc3d66c7533f470b8b811469d2dba2db43af9518ea0083`) at **`2026-12-23 15:08:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Sheil-Small_covering_problem_expanded_v4.pdf.tsr` certifies `Goel_Sheil-Small_covering_problem_expanded_v4.pdf` (SHA-256 `f1f5a43b1e7ebae537ba270a1860031d3e7ed828c9b7cc29c5f95fdd47e6feb7`) at **`2026-12-23 15:08:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5d2776013db445603bbc3d66c7533f470b8b811469d2dba2db43af9518ea0083`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:08 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Sheil-Small_covering_problem_expanded_v4.pdf.ots` certifies `Goel_Sheil-Small_covering_problem_expanded_v4.pdf` (SHA-256 `f1f5a43b1e7ebae537ba270a1860031d3e7ed828c9b7cc29c5f95fdd47e6feb7`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:08 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Sheil-Small_covering_problem_expanded_v4.pdf` and `Goel_Sheil-Small_covering_problem_expanded_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
