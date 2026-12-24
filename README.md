# Sheil-Small's (1974) covering problem has a positive answer

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Version:** v5  
**Permanent record:** https://mathpreprints.org/MLQSW.JGYAL  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25551213  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.23908506  
**Preprint (Hexagon):** https://hexagonmath.org/2611.00154

- **Expanded edition (`v4`, 11 pages):** [Zenodo (`v4`)](https://doi.org/10.5281/zenodo.25570598) · [Zenodo (all versions)](https://doi.org/10.5281/zenodo.23908407) · [Hexagon](https://hexagonmath.org/2611.00519) · [Permanent record](https://mathpreprints.org/KHXPQ.PVMPJ)

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_sheil-small-1974-covering/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). Theorem 3.1, Theorem 4.1, the answer to Sheil-Small's problem in its three forms (for self-inversive polynomials, for zeros symmetric with respect to the unit circle, and for zeros symmetric under z → 1/z, as the problem is printed), and Examples 5.1 and 5.2 are proved in Lean. Theorem 4.1 and the three forms of the answer take one published theorem as a hypothesis, Theorem 3.4 of the paper: if all zeros of a nonconstant polynomial lie on the unit circle, each coefficient has modulus at most M/2 (O'Hara and Rodriguez 1974, Saff and Sheil-Small 1974, Kristiansen 1979 and 1980). Theorem 3.1 and the two examples assume no result of the literature. Both forms with symmetric zeros assume P(0) ≠ 0, as Lemma 2.1 of the paper does; the problem as printed does not say it. In Example 5.2 Lean proves that P has a zero in the disc, not where. Also proved in Lean, but not among the compared theorems, are Lemmas 2.1, 2.2 and 3.2, Proposition 3.3, Corollary 3.5 (given Theorem 3.4), and Remark 4.2, in part as implications from the bound for k ≠ n/2. Not formalized, besides smaller remarks: Theorem 3.4 itself, the figures, and the expanded edition of the paper.

Theorem numbers as in version 5 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000239&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_sheil-small-1974-covering/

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
