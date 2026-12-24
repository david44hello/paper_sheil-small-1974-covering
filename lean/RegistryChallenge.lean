/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Sheil-Small's covering problem of 1974 has a positive answer

The definitions and the seven compared theorems of the formalization of the paper
https://doi.org/10.5281/zenodo.23908506, with its numbers. The proofs are open here and complete in
the library `Sheil`, which has the same definitions.

**The problem.** Let `P(z) = a_0 + a_1 z + ⋯ + a_n z^n`, of degree `n ≥ 1`, be self-inversive: its zeros
are symmetric with respect to the unit circle. Does the image `P(𝔻)` of the open unit disc contain a disc of
radius `A = max |a_k|`? Sheil-Small asked this in 1974, Problem 4.24 in the problem book of Hayman
and Lingham.

**The answer.** Yes, for every polynomial that is not constant and has `|a_k| = |a_{n-k}|` for all
`k` (Theorem 4.1). Self-inversive polynomials have this property, and so have the polynomials with
`P(0) ≠ 0` whose zeros, with multiplicities, are symmetric under `ζ ↦ 1/ζ`, as the problem is printed. The radius is best possible
(Examples 5.1 and 5.2). If all zeros lie on the unit circle, the largest disc in `P(𝔻)` has the
radius `M/2`, where `M` is the maximum of `|P|` on the unit circle (Theorem 3.1).

**What is a hypothesis.** Theorem 4.1 and its three consequences use one published theorem, the
bound `|a_k| ≤ M/2` for nonconstant polynomials with all zeros on the unit circle. It is the hypothesis
`CoefHalfMax`. Theorem 3.1 and the two examples do not need it.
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

namespace Sheil.Paper

open Sheil Polynomial ComplexConjugate

/-- Theorem 3.1. Let `P` be a polynomial of degree at least 1 with all its zeros on the unit circle,
and let `|ζ| = 1` with `|P(ζ)| = M(P)`.
(1) `P(𝔻)` contains the open disc with centre `P(ζ)/2` and radius `M(P)/2`.
(2) Every open disc in `P(𝔻)` has radius at most `M(P)/2`.
(3) `P(𝔻)` contains an open disc of radius `A(P)` if and only if `2 A(P) ≤ M(P)`.
The coefficient bound of Theorem 3.4 is not a hypothesis here. -/
theorem thm_3_1 (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree) (hz : ZerosOnCircle P) (ζ : ℂ)
    (hζ : ‖ζ‖ = 1) (hM : ‖P.eval ζ‖ = maxMod P) :
    Metric.ball (P.eval ζ / 2) (maxMod P / 2) ⊆ discImage P ∧
    (∀ c : ℂ, ∀ r : ℝ, Metric.ball c r ⊆ discImage P → r ≤ maxMod P / 2) ∧
    ((∃ c : ℂ, Metric.ball c (coefMaxDeg P) ⊆ discImage P) ↔ 2 * coefMaxDeg P ≤ maxMod P) := by
  sorry

/-- Theorem 4.1 (the covering theorem), with the published coefficient bound of Theorem 3.4 as the
hypothesis `hCoef`. Let `n ≥ 1`, and let `P` be a polynomial of degree at most `n` that is not
constant, with `|a_k| = |a_{n-k}|` for `0 ≤ k ≤ n`. Then `P(𝔻)` contains an open disc of radius
`A = max_{0 ≤ k ≤ n} |a_k|`. -/
theorem thm_4_1 (hCoef : CoefHalfMax) (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hdeg : P.natDegree ≤ n)
    (hnc : 0 < P.natDegree) (hmir : Mirror n P) :
    ∃ c : ℂ, Metric.ball c (coefMax n P) ⊆ discImage P := by
  sorry

/-- The answer to Sheil-Small's question (abstract and Section 1), with the published coefficient
bound of Theorem 3.4 as the hypothesis `hCoef`: if `P` is self-inversive, that is, of degree at
least 1 with `P* = λ P` for a constant `λ` with `|λ| = 1`, then `P(𝔻)` contains an open disc of
radius `A(P)`. -/
theorem abs_self_inversive (hCoef : CoefHalfMax) (P : ℂ[X]) (hP : SelfInversive P) :
    ∃ c : ℂ, Metric.ball c (coefMaxDeg P) ⊆ discImage P := by
  sorry

/-- The same answer in terms of the zeros (Section 1), with the published coefficient bound of
Theorem 3.4 as the hypothesis `hCoef`: if `P` has degree at least 1, `P(0) ≠ 0`, and the zeros of
`P` are symmetric under `ζ ↦ 1/ζ̄`, with multiplicities, then `P(𝔻)` contains an open disc of
radius `A(P)`. -/
theorem abs_zeros_conj_inv (hCoef : CoefHalfMax) (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree)
    (h0 : P.eval 0 ≠ 0) (hsym : ZerosSymmConjInv P) :
    ∃ c : ℂ, Metric.ball c (coefMaxDeg P) ⊆ discImage P := by
  sorry

/-- The answer for the definition that is printed in Problem 4.24 (abstract and Section 1), with the
published coefficient bound of Theorem 3.4 as the hypothesis `hCoef`: if `P` has degree at least 1,
`P(0) ≠ 0`, and the zeros of `P` are symmetric under `ζ ↦ 1/ζ`, with multiplicities, then `P(𝔻)`
contains an open disc of radius `A(P)`. -/
theorem abs_zeros_inv (hCoef : CoefHalfMax) (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree)
    (h0 : P.eval 0 ≠ 0) (hsym : ZerosSymmInv P) :
    ∃ c : ℂ, Metric.ball c (coefMaxDeg P) ⊆ discImage P := by
  sorry

/-- Example 5.1. Let `n ≥ 1` and `P(z) = 1 + z^n`. Then `|a_k| = |a_{n-k}|` for `0 ≤ k ≤ n`, the
degree of `P` is `n`, `A(P) = 1`, and `P(𝔻)` is the open disc with centre 1 and radius 1. Every open
disc in `P(𝔻)` has radius at most 1, and no closed disc of radius 1 lies in `P(𝔻)`. So in
Theorem 4.1 the radius cannot be increased, and "open" cannot be replaced by "closed". -/
theorem ex_5_1 (n : ℕ) (hn : 1 ≤ n) :
    Mirror n (polyOnePlusPow n) ∧ (polyOnePlusPow n).natDegree = n ∧
    coefMaxDeg (polyOnePlusPow n) = 1 ∧
    discImage (polyOnePlusPow n) = Metric.ball 1 1 ∧
    (∀ c : ℂ, ∀ r : ℝ, Metric.ball c r ⊆ discImage (polyOnePlusPow n) → r ≤ 1) ∧
    (∀ c : ℂ, ¬ Metric.closedBall c 1 ⊆ discImage (polyOnePlusPow n)) := by
  sorry

/-- Example 5.2. Let `a ≥ 4` be a real number, `m ≥ 1` and `P(z) = 1 + a z^m + z^{2m}`.
(1) If `z^m = e^{iθ}` with a real `θ`, then `P(z) = e^{iθ} (a + 2 cos θ)` and
`Re P(z) = a cos θ + 2 cos² θ`.
(2) For `x ∈ [-1, 1]` the function `a x + 2 x²` has the derivative `a + 4x ≥ 0`, and its value lies
in `[2 - a, 2 + a]`.
(3) `P(𝔻)` lies in the strip `2 - a < Re w < 2 + a`.
(4) Every open disc in `P(𝔻)` has radius at most `a`.
(5) `P` has degree `2m`, `|a_k| = |a_{2m-k}|` for `0 ≤ k ≤ 2m`, and `A(P) = a`.
(6) The number `E = a_{2m-m} / conj(a_m)` of the proof of Theorem 4.1 is 1.
(7) `P(𝔻)` contains the open disc with centre 2 and radius `a`, and `P` has a zero in `𝔻`.
The coefficient bound of Theorem 3.4 is not a hypothesis here. -/
theorem ex_5_2 (a : ℝ) (ha : 4 ≤ a) (m : ℕ) (hm : 1 ≤ m) :
    (∀ z : ℂ, ∀ θ : ℝ, z ^ m = Complex.exp (θ * Complex.I) →
      (polyLimacon a m).eval z = Complex.exp (θ * Complex.I) * ((a : ℂ) + 2 * Real.cos θ) ∧
      ((polyLimacon a m).eval z).re = a * Real.cos θ + 2 * Real.cos θ ^ 2) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun y : ℝ => a * y + 2 * y ^ 2) (a + 4 * x) x ∧ 0 ≤ a + 4 * x ∧
      2 - a ≤ a * x + 2 * x ^ 2 ∧ a * x + 2 * x ^ 2 ≤ 2 + a) ∧
    (∀ w ∈ discImage (polyLimacon a m), 2 - a < w.re ∧ w.re < 2 + a) ∧
    (∀ c : ℂ, ∀ r : ℝ, Metric.ball c r ⊆ discImage (polyLimacon a m) → r ≤ a) ∧
    (polyLimacon a m).natDegree = 2 * m ∧ Mirror (2 * m) (polyLimacon a m) ∧
    coefMaxDeg (polyLimacon a m) = a ∧
    (polyLimacon a m).coeff (2 * m - m) / conj ((polyLimacon a m).coeff m) = 1 ∧
    Metric.ball 2 a ⊆ discImage (polyLimacon a m) ∧
    (∃ z ∈ unitDisc, (polyLimacon a m).eval z = 0) := by
  sorry

end Sheil.Paper
