# Sheil-Small's (1974) covering problem has a positive answer

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Version:** v5  
**Permanent record:** https://mathpreprints.org/MLQSW.JGYAL  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25551213  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.23908506  
**Preprint (Hexagon):** https://hexagonmath.org/2611.00154

- **Expanded edition (`v4`, 11 pages):** [Zenodo (`v4`)](https://doi.org/10.5281/zenodo.25570598) · [Zenodo (all versions)](https://doi.org/10.5281/zenodo.23908407) · [Hexagon](https://hexagonmath.org/2611.00519) · [Permanent record](https://mathpreprints.org/KHXPQ.PVMPJ)

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_sheil-small-1974-covering/tree/v3.20/lean (checked with `lake comparator` using `nanoda` 0.4.32). 47 of 55 checked statements are proved unconditionally (Lemmas 2.1, 2.2, and 3.2, Theorem 3.1, Proposition 3.3, Examples 5.1 and 5.2, Remark 4.2 in part as implications from the bound for k ≠ n/2, Figure 2, the note after Theorem 3.4, the steps in the proof of Theorem 4.1 that do not use Theorem 3.4, and single claims of the introduction, with one example no longer printed), and 8 (Theorem 4.1 and its cases for self-inversive polynomials and for zeros symmetric under taking reciprocals, Corollary 3.5, the polynomial of Figure 1, and Theorem 3.4 which only restates the axiom) are proved using 1 explicitly declared cited axiom (the bound of O'Hara, Rodriguez, Saff, Sheil-Small, and Kristiansen in Theorem 3.4, not formalized in Lean). All expanded-edition additions beyond Sections 2–5 (the ray description of the image of a self-inversive polynomial, the two additional examples, and the trigonometric form of the middle case) are not formalized as stated.

The files in [`lean/`](lean/) on `main` have the same code as at tag `v3.20`; only the license header is new.

## What is in this repository

- `paper/` — PDF of the short edition (`v5`, 9 pages).
- `tex/` — LaTeX source and figure files of the short edition (`v5`).
- `paper/Goel_Sheil-Small_covering_problem_expanded_v4.pdf` and `tex_expanded/` — PDF and LaTeX source of the expanded edition (`v4`, 11 pages).
- `lean/` — Lean 4 proof of the short paper's results and verification scripts.

## Building the PDF

```bash
cd tex && pdflatex Goel_Sheil-Small_covering_problem_v5.tex && pdflatex Goel_Sheil-Small_covering_problem_v5.tex
```

## Licensing

- **Paper PDF and LaTeX source (`paper/`, `tex/`):** Copyright (C) Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization and repository code (`lean/`):** Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (47 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 16:11:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:13:56 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981274** (`2026-12-23 04:28:17 UTC`)
- **`expanded-v4`** — [`timestamps/expanded-v4/TIMESTAMP_PROOF.md`](timestamps/expanded-v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v4/SHA256SUMS.txt`](timestamps/expanded-v4/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:08:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981319** (`2026-12-23 15:19:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
