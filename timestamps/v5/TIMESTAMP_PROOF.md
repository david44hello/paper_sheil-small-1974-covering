# Cryptographic Timestamp Proof — paper_sheil-small-1974-covering (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_sheil-small-1974-covering (v5)`
- **Proof Package Generated:** `2026-12-23 04:13:58 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b061f3ae9a821b9692c1b14fc4a2b807ec99faf47038ea9a04627f3f16c01ec5`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:13:56 UTC** (signed by DigiCert, serial `0x43A5C5F89BDBF80778511B1E8FD8ABA2`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:13 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Sheil-Small_covering_problem_v5_frozen.pdf` | 384,568 | `54211a9e93140592644d937ab5a78768e9ac2d1e227bf1e55a112603910776dd` |
| `Goel_Sheil-Small_covering_problem_v5.tex` | 36,122 | `af01b9a1920b99cdb1d346a5a044aa5e440efa49fc1ec8637815091b5d530e28` |
| `Goel_Sheil-Small_covering_problem_v5_source.zip` | 16,119 | `db6c2316eca1e2db796bcfa1478b494e68053f7660bd9a26cca1d5bb6a98f63c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b061f3ae9a821b9692c1b14fc4a2b807ec99faf47038ea9a04627f3f16c01ec5`) at **`2026-12-23 04:13:56 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Sheil-Small_covering_problem_v5_frozen.pdf.tsr` certifies `Goel_Sheil-Small_covering_problem_v5_frozen.pdf` (SHA-256 `54211a9e93140592644d937ab5a78768e9ac2d1e227bf1e55a112603910776dd`) at **`2026-12-23 04:13:56 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b061f3ae9a821b9692c1b14fc4a2b807ec99faf47038ea9a04627f3f16c01ec5`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:13 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Sheil-Small_covering_problem_v5_frozen.pdf.ots` certifies `Goel_Sheil-Small_covering_problem_v5_frozen.pdf` (SHA-256 `54211a9e93140592644d937ab5a78768e9ac2d1e227bf1e55a112603910776dd`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:13 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551213
- **GitHub:** https://github.com/david44hello/paper_sheil-small-1974-covering/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551213`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_sheil-small-1974-covering/tree/v5`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_sheil-small-1974-covering`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Sheil-Small_covering_problem_v5_frozen.pdf` and `Goel_Sheil-Small_covering_problem_v5_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
