# Notes on scope

## Assumptions

No file declares an axiom. Four of the compared theorems, `thm_4_1`, `abs_self_inversive`, `abs_zeros_conj_inv` and `abs_zeros_inv`, have the hypothesis `CoefHalfMax`. It is a published theorem on polynomials of degree at least 1 with all zeros on the unit circle: $|a_k|\le M/2$ for every k.

| Coefficients | Source |
| --- | --- |
| all k except the middle one | P. J. O'Hara and R. S. Rodriguez, *Some properties of self-inversive polynomials*, Proc. Amer. Math. Soc. 44 (1974), 331–335, Theorem 3 |
| the same | E. B. Saff and T. Sheil-Small, *Coefficient and integral mean estimates for algebraic and trigonometric polynomials with restricted zeros*, J. London Math. Soc. (2) 9 (1974), 16–22, Theorem 3 |
| the middle one, k = n/2 | G. K. Kristiansen, *Some inequalities for algebraic and trigonometric polynomials*, J. London Math. Soc. (2) 20 (1979), 300–314, with the correction (2) 22 (1980), 575–576 |

**Does the hypothesis contain the result?** No. It speaks only about polynomials with all zeros on the unit circle. The problem is about all self-inversive polynomials. For $1+4z+z^2$, for example, $M/2=3$ is smaller than $A=4$, so the bound fails there, and the theorem still gives a disc of radius 4.

## Can the conditions hold together?

- **Theorem 3.1.** $P=1+z^n$ has all zeros on the unit circle and its maximum modulus at $\zeta=1$.
- **Theorem 4.1 and the three forms of the answer.** $1+4z+z^2$ satisfies all conditions. Its zeros are not on the unit circle. $1+3iz+z^2$ has zeros that are symmetric under $\zeta\mapsto1/\zeta$ and is not self-inversive.

## Conventions and default values

- **Degree.** In Theorem 4.1 the number n is given, P has degree at most n, and $a_n$ may be 0. In the other theorems n is the degree.
- **Discs.** All discs are open, `Metric.ball c r`. For $r\le0$ the ball is empty, and the upper bounds for r hold because the bounds are positive.
- **Suprema.** The unit circle is compact and not empty, so `maxMod` is a maximum. `coefMax` is a maximum over a finite nonempty set.
- **The point 0.** Lean has $1/0=0$, so the symmetry of zeros says nothing about ζ = 0. Both theorems with this symmetry assume $P(0)\ne0$.
- **The zero polynomial.** All theorems assume that the degree is at least 1.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
