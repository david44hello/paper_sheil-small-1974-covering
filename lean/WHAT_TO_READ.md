# What to read

This guide explains what the Lean files prove about *Sheil-Small's (1974) covering problem has a positive answer* and where to look.

## The short version

1. All definitions of the compared theorems are in `Sheil/Core.lean`.
2. `RegistryChallenge.lean` has the same definitions and the seven theorems with open proofs. It is short, about 200 lines.
3. `Sheil/Paper/Statements.lean` has these theorems, the lemmas of the paper and its smaller remarks. The proofs are in `Sheil/Proofs/`.

To trust the result, read `RegistryChallenge.lean`. Lean checks the rest.

## The definitions

- **Image and size.** `discImage P` is $P(\mathbb D)$. `coefMaxDeg P` is $A(P)=\max_k|a_k|$, and `coefMax n P` is the maximum over $0\le k\le n$, for Theorem 4.1, where P has degree at most n. `maxMod P` is $M(P)=\max_{|z|=1}|P(z)|$.
- **Classes of polynomials.** `Mirror n P` says $|a_k|=|a_{n-k}|$ for $0\le k\le n$. `pstar n P` is $P^*(z)=\sum_k\overline{a_{n-k}}z^k$, and `SelfInversive P` says that P has degree $n\ge1$ and $P^*=\lambda P$ with $|\lambda|=1$. `ZerosSymmConjInv P` and `ZerosSymmInv P` say that ζ and $1/\bar\zeta$, or ζ and $1/\zeta$, have the same multiplicity as zeros of P. `ZerosOnCircle P` says that all zeros lie on the unit circle.
- **The published bound.** `CoefHalfMax` is the statement $|a_k|\le M(P)/2$ for every polynomial of degree at least 1 with all zeros on the unit circle and every k, Theorem 3.4 of the paper.
- **Examples.** `polyOnePlusPow n` is $1+z^n$, `polyLimacon a m` is $1+az^m+z^{2m}$.

## The theorems and their conditions

| Paper | Lean | Conditions to know |
| --- | --- | --- |
| Theorem 3.1 | `thm_3_1` | degree at least 1, all zeros on the unit circle, ζ a point of maximum modulus. The disc is $D(P(\zeta)/2,M/2)$, no open disc in the image has a larger radius, and a disc of radius A exists exactly if $2A\le M$ |
| Theorem 4.1 | `thm_4_1` | given `CoefHalfMax`. P is not constant, has degree at most n and $\lvert a_k\rvert=\lvert a_{n-k}\rvert$ |
| Section 1 | `abs_self_inversive` | given `CoefHalfMax`. P has degree at least 1 and $P^*=\lambda P$ |
| Section 1, Lemma 2.1 | `abs_zeros_conj_inv`, `abs_zeros_inv` | given `CoefHalfMax`. P has degree at least 1, $P(0)\ne0$, and the zeros are symmetric with their multiplicities. The second one is the problem as it is printed |
| Example 5.1 | `ex_5_1` | every $n\ge1$ |
| Example 5.2 | `ex_5_2` | real $a\ge4$ and $m\ge1$ |

## How the proof goes

1. **Omitted values.** Let w be a value that P omits on the disc. Then $H=P-w$ has no zero there. So $|zH'(z)|\le|nH(z)-zH'(z)|$ on the unit circle, and the Hermitian form of Schur and Cohn of H is positive semidefinite.
2. **Zeros on the circle (Theorem 3.1).** At a point ζ of maximum modulus, $\zeta P'(\zeta)=\tfrac n2P(\zeta)$. The inequality of step 1 puts every omitted value at distance at least $M/2$ from $P(\zeta)/2$. The other direction uses the size of P on the circle.
3. **The general case (Theorem 4.1).** If $a_0=0$, a 2 × 2 minor of the form gives $|w|\ge A$. Otherwise normalize to $a_0=a_n=1$, so that $A\ge1$. If $A=1$, the first diagonal entry of the form gives $|w-1|\ge1$ for every omitted value w, so all of $D(1,1)$ is taken. If $A>1$, there is an index j with $|a_j|=A$ and $0<j<n$. With $E=a_{n-j}/\overline{a_j}$ the minor for 0 and j shows that all of $D(1+E,A)$ is taken, except perhaps the one value $1-E$.
4. **The exceptional value.** If $1-E$ is omitted, all zeros of $P-(1-E)$ lie on the unit circle, and this polynomial has the same A. Now Theorem 3.1 and the published bound $M\ge2A$ give the disc.

## Where Lean and the paper differ

- **The published bound is a hypothesis.** The paper cites it in the proof of Theorem 4.1. Lean has it as `hCoef : CoefHalfMax` in the statement.
- **The word "domain".** The paper says that P maps the disc onto a domain that contains the open disc. The compared theorems state the open disc. That the image is open and connected is `abs_domain` in the library.
- **$P(0)\ne0$** stands in the two theorems on zeros, as in Lemma 2.1 of the paper. The problem as printed does not say it.
- **Example 5.2.** Lean states that P has a zero in the disc. The paper also says where it is.

## What is not covered

- The expanded edition of the paper with further results.
- The lemmas and remarks of the paper are proved in the library and are not compared, Corollary 3.5 given `CoefHalfMax`. Theorem 3.4 is cited and not proved.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
