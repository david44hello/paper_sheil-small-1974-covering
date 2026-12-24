<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000239](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000239&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_sheil-small-1974-covering/
<!-- LIVE-LINKS-END -->

# Sheil-Small's (1974) covering problem has a positive answer — Lean 4 proof

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_sheil-small-1974-covering).

This folder is a Lean 4 proof of the paper's results.

## Directions to Reproduce

Install Git, Lean (https://lean-lang.org/install/), Python 3 and ripgrep, then run:

```bash
git clone --branch v3.20 --single-branch https://github.com/david44hello/paper_sheil-small-1974-covering.git
cd paper_sheil-small-1974-covering/lean
./check.sh
```

Its last lines look like:

```
FINAL GATE PASS: placeholders only as whole bodies of the 0 listed OPEN rows; statuses match the list.
PASS (final): project builds; source policy passes; the only gaps are the listed OPEN rows.
```

The proof takes one published result as given: the coefficient bound of Theorem 3.4 (O'Hara and Rodriguez, Saff and Sheil-Small, Kristiansen), stated in Sheil/Cited/CoefHalfMax.lean; [AUDIT.md](AUDIT.md) and [AUDIT_NOTES.md](AUDIT_NOTES.md) show where it is used.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
