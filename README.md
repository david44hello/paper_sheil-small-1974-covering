# Sheil-Small's (1974) covering problem has a positive answer

Lean 4 formalization of the main theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.23908506](https://doi.org/10.5281/zenodo.23908506)).

Let $`P(z)=a_0+a_1z+\dots+a_nz^n`$ be a self-inversive polynomial of degree $`n\ge1`$, which means that its zeros are symmetric with respect to the unit circle. Does P map the open unit disc $`\mathbb D`$ onto a set that contains a disc of radius $`A=\max_k|a_k|`$? T. Sheil-Small asked this in 1974. It is Problem 4.24 in *Research Problems in Function Theory* by Hayman and Lingham. The answer is yes.

## What is compared

[`lean/RegistryChallenge.lean`](lean/RegistryChallenge.lean) has the definitions and seven theorems. It imports Mathlib only. The library in `lean/Sheil/` proves them, and [`lean/RegistrySolution.lean`](lean/RegistrySolution.lean) collects them. $`D(c,r)`$ is the open disc with centre $`c`$ and radius $`r`$, and $`M=\max_{|z|=1}|P(z)|`$.

| Paper | Lean | Result | Uses the coefficient bound |
| --- | --- | --- | --- |
| Theorem 4.1 | `thm_4_1` | if P is not constant and $`\lvert a_k\rvert=\lvert a_{n-k}\rvert`$ for all k, then $`P(\mathbb D)`$ contains an open disc of radius A | yes |
| Section 1 | `abs_self_inversive` | the answer for self-inversive polynomials of degree at least 1, $`P^*=\lambda P`$ with $`\lvert\lambda\rvert=1`$ | yes |
| Section 1 | `abs_zeros_conj_inv` | the same for P of degree at least 1 whose zeros, with multiplicities, are symmetric under $`\zeta\mapsto1/\bar\zeta`$, if $`P(0)\ne0`$ | yes |
| Section 1 | `abs_zeros_inv` | the same for P of degree at least 1 whose zeros, with multiplicities, are symmetric under $`\zeta\mapsto1/\zeta`$, as the problem is printed, if $`P(0)\ne0`$ | yes |
| Theorem 3.1 | `thm_3_1` | if P has degree at least 1 and all zeros lie on the unit circle, the largest open disc in $`P(\mathbb D)`$ has radius $`M/2`$ | no |
| Example 5.1 | `ex_5_1` | $`1+z^n`$ with $`n\ge1`$ has $`A=1`$ and the image $`D(1,1)`$, so the radius A is best possible and the disc has to be open | no |
| Example 5.2 | `ex_5_2` | $`1+az^m+z^{2m}`$ with real $`a\ge4`$ and $`m\ge1`$: the image contains $`D(2,a)`$ and no larger disc | no |

**What is assumed.** One published theorem is a hypothesis, `CoefHalfMax`: if all zeros of a polynomial of degree at least 1 lie on the unit circle, then $`|a_k|\le M/2`$ for all k. It was proved by O'Hara and Rodriguez (1974) and by Saff and Sheil-Small (1974) for all coefficients except the middle one, and by Kristiansen (1979, with a correction in 1980) for the middle one. Four of the seven theorems use it. The new part of the paper, the reduction of the general case to polynomials with all zeros on the unit circle, is proved here.

The guide in the folder [`lean`](lean/README.md) explains the definitions, the conditions of each theorem and how the proof goes.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
