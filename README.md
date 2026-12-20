# Sheil-Small's (1974) covering problem has a positive answer

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Paper (Short Edition `v4`, December 20, 2026)

- **Short edition (`v4`, 9 pages; Page-1 Lean verification summary update, mathematics and Lean source unchanged):** [paper/Goel_Sheil-Small_covering_problem_v4.pdf](paper/Goel_Sheil-Small_covering_problem_v4.pdf) (`MD5 9682e52d03e7e71ed798e29d754a452e`)
  - **Hexagon Math (Short):** https://hexagonmath.org/2611.00154
  - **Zenodo (`v4`):** https://doi.org/10.5281/zenodo.25455508 · **Zenodo (Short, all versions):** https://doi.org/10.5281/zenodo.23908506
  - **Public LaTeX source (`v4`):** [tex/P025_short.tex](tex/P025_short.tex) (`MD5 39fdb2f3a180a6176b6ba838362b86fc`), [tex/P025_body.tex](tex/P025_body.tex) (`MD5 a6ef00d7b5c25b41da9c6a17aa9d0f71`, 616 lines), and figure sources in [tex/](tex/)
- **Expanded edition (separate from Lean formalization):** [Hexagon Math](https://hexagonmath.org/2611.00519) · [Zenodo](https://doi.org/10.5281/zenodo.23908407)

## Lean 4 Verification Scope

These results (short edition) are verified in Lean 4 given the stated hypotheses described next, checked with `lake comparator` using `nanoda 0.4.32`:

- **Linked Lean snapshot:** [`v3.20/lean`](https://github.com/david44hello/paper_sheil-small-1974-covering/tree/v3.20/lean) (commit `ab64f130`, Lean tree `9a7c7f2a`) — all 52 claims of the short paper (55 comparator targets: 43 claims proved unconditionally and 8 derived from the single stated published coefficient bound of Theorem 3.4, O'Hara–Rodriguez 1974, Saff–Sheil-Small 1974, Kristiansen 1979–1980, taken as a single cited axiom `Sheil.Cited.coef_half_max`, plus 1 cited); expanded-version results lie outside this formalization.
- **[lean/](lean/) on `main` (`75df6e6d`):** Code-equivalent to `v3.20/lean` (`9a7c7f2a`), differing only in the Apache License 2.0 copyright header added in commit `4af62d30` (`lean/` files remain untouched in `v4`). Click [lean/](lean/) to see the proof, what it takes as given, and how to check it.

## What is in this repository

- `paper/` — frozen PDF of the short edition (`v4`).
- `tex/` — public LaTeX source and TikZ figure sources for the short edition (`v4`).
- `lean/` — Lean 4 proof of the short paper's results and verification scripts.

## Building the PDF

```bash
cd tex && pdflatex P025_short.tex && pdflatex P025_short.tex
```

## Licensing

- **Paper PDF and LaTeX source (`paper/`, `tex/`):** Copyright (C) Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization and repository code (`lean/`):** Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (47 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 16:11:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
