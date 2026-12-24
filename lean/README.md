# Lean 4 formalization: Sheil-Small's (1974) covering problem has a positive answer

This folder proves Theorems 3.1 and 4.1 of the paper, the answer to the problem in its three forms, and Examples 5.1 and 5.2.

- **One hypothesis from the literature:** `CoefHalfMax`, the bound of the coefficients by half the maximum of |P(z)| for |z| = 1, for nonconstant polynomials with all zeros on the unit circle. Theorem 4.1 and the three forms of the answer use it. Theorem 3.1 and the examples do not.

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the seven compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
