/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Definitions of the compared theorems

All definitions that the seven compared theorems use, in the order of the statement file
`RegistryChallenge.lean` and with the same words: the image of the unit disc, the numbers `A` and
`M` of a polynomial, the published coefficient bound of Theorem 3.4 as a proposition, the classes
of polynomials of Sections 1, 2 and 4, and the polynomials of Examples 5.1 and 5.2.
-/

@[expose] public section

namespace Sheil

open Polynomial ComplexConjugate

/-! ## 1. The image of the unit disc and the numbers `A` and `M` (Section 1) -/

/-- The open unit disc `𝔻 = {z ∈ ℂ : |z| < 1}`. -/
def unitDisc : Set ℂ := Metric.ball (0 : ℂ) 1

/-- The image `P(𝔻) = {P(z) : |z| < 1}` of the open unit disc under the polynomial `P`. -/
def discImage (P : ℂ[X]) : Set ℂ := (fun z => P.eval z) '' unitDisc

/-- `A = max_{0 ≤ k ≤ n} |a_k|`, the largest modulus of the coefficients `a_0, ..., a_n` of `P`
(Theorem 4.1, where `P` has degree at most `n`). Coefficients with an index above `n` do not
count. -/
noncomputable def coefMax (n : ℕ) (P : ℂ[X]) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => ‖P.coeff k‖)

/-- `A(P) = max_{0 ≤ k ≤ n} |a_k|` with `n` the degree of `P` (Section 1). -/
noncomputable def coefMaxDeg (P : ℂ[X]) : ℝ := coefMax P.natDegree P

/-- `M(P) = max_{|z| = 1} |P(z)|` (Section 1), written as the supremum of the values `|P(z)|` on the
unit circle. The circle is compact, so the supremum is a maximum. -/
noncomputable def maxMod (P : ℂ[X]) : ℝ :=
  sSup ((fun z => ‖P.eval z‖) '' Metric.sphere (0 : ℂ) 1)

/-! ## 2. Zeros on the unit circle and the published coefficient bound (Section 3) -/

/-- All zeros of `P` in `ℂ` lie on the unit circle: `P(z) = 0` implies `|z| = 1`. The zero
polynomial does not satisfy this, and a constant `c ≠ 0`, which has no zeros, does. -/
def ZerosOnCircle (P : ℂ[X]) : Prop := ∀ z : ℂ, P.IsRoot z → ‖z‖ = 1

/-- The statement of Theorem 3.4, a published theorem that is not proved here. It is the hypothesis
`hCoef` of the theorems that need it. For every complex polynomial `P` of degree `n ≥ 1` with all
its zeros on the unit circle, every coefficient `a_k` with `0 ≤ k ≤ n` satisfies `|a_k| ≤ M(P) / 2`,
where `M(P)` is the maximum of `|P(z)|` on the unit circle, written out as in `maxMod`.
Sources: P. J. O'Hara and R. S. Rodriguez, Proc. Amer. Math. Soc. 44 (1974), 331-335, Theorem 3,
and E. B. Saff and T. Sheil-Small, J. London Math. Soc. (2) 9 (1974), 16-22, Theorem 3, for
`k ≠ n/2`. For the middle coefficient `k = n/2`: G. K. Kristiansen, J. London Math. Soc. (2) 20
(1979), 300-314, with the correction (2) 22 (1980), 575-576. -/
def CoefHalfMax : Prop :=
  ∀ P : ℂ[X], 1 ≤ P.natDegree → (∀ z : ℂ, P.IsRoot z → ‖z‖ = 1) →
    ∀ k ≤ P.natDegree, ‖P.coeff k‖ ≤ sSup ((fun z => ‖P.eval z‖) '' Metric.sphere (0 : ℂ) 1) / 2

/-! ## 3. The classes of polynomials (Sections 1, 2 and 4) -/

/-- Condition (4) of Theorem 4.1: the coefficients of `P` satisfy `|a_k| = |a_{n-k}|` for
`0 ≤ k ≤ n`. -/
def Mirror (n : ℕ) (P : ℂ[X]) : Prop := ∀ k ≤ n, ‖P.coeff k‖ = ‖P.coeff (n - k)‖

/-- The polynomial `H* = Σ_{k=0}^{n} conj(h_{n-k}) z^k`, where `h_j` is the coefficient of `z^j` in
`H` (Sections 1 and 2). If `H` has degree at most `n`, then `H*(z) = z^n conj(H(1/z̄))` for every
`z ≠ 0`. The coefficient `h_n` may be zero. -/
noncomputable def pstar (n : ℕ) (H : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (conj (H.coeff (n - k))) * X ^ k

/-- `P` is self-inversive (Section 1): the degree `n` of `P` is at least 1, and `P* = λ P` for a
constant `λ` with `|λ| = 1`, where `P*` is formed with this `n`. -/
def SelfInversive (P : ℂ[X]) : Prop :=
  1 ≤ P.natDegree ∧ ∃ lam : ℂ, ‖lam‖ = 1 ∧ pstar P.natDegree P = C lam * P

/-- The zeros of `P` are symmetric under `ζ ↦ 1/ζ̄`, with multiplicities (Section 1 and
Lemma 2.1(a)): for every `ζ ∈ ℂ` the multiplicity of `ζ` as a zero of `P` is the multiplicity of
`1/ζ̄`, where multiplicity 0 means that the point is not a zero. At `ζ = 0` Lean has `1/0 = 0`, so
the condition says nothing there. The theorems that use it assume `P(0) ≠ 0`. -/
def ZerosSymmConjInv (P : ℂ[X]) : Prop :=
  ∀ ζ : ℂ, P.rootMultiplicity ζ = P.rootMultiplicity (conj ζ)⁻¹

/-- The zeros of `P` are symmetric under `ζ ↦ 1/ζ`, with multiplicities (the problem as printed,
Section 1, and Lemma 2.1(b)): for every `ζ ∈ ℂ` the multiplicity of `ζ` as a zero of `P` is the
multiplicity of `1/ζ`, where multiplicity 0 means that the point is not a zero. At `ζ = 0` Lean has
`1/0 = 0`, so the condition says nothing there. The theorems that use it assume `P(0) ≠ 0`. -/
def ZerosSymmInv (P : ℂ[X]) : Prop :=
  ∀ ζ : ℂ, P.rootMultiplicity ζ = P.rootMultiplicity ζ⁻¹

/-! ## 4. The polynomials of Section 5 -/

/-- The polynomial `1 + z^n` of Example 5.1. -/
noncomputable def polyOnePlusPow (n : ℕ) : ℂ[X] := 1 + X ^ n

/-- The polynomial `1 + a z^m + z^{2m}` of Example 5.2, with a real number `a`. -/
noncomputable def polyLimacon (a : ℝ) (m : ℕ) : ℂ[X] := 1 + C (a : ℂ) * X ^ m + X ^ (2 * m)

end Sheil
