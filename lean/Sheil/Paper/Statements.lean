/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Sheil.Core
public import Sheil.Defs.Basic
public import Sheil.Defs.Examples
public import Sheil.Proofs.Lemma21
public import Sheil.Proofs.Lemma22
public import Sheil.Proofs.Sec3
public import Sheil.Proofs.Sec4
public import Sheil.Proofs.SchurIdentity
public import Sheil.Proofs.Rows
public import Sheil.Proofs.ExSmall
public import Sheil.Proofs.ExCardioid
public import Sheil.Proofs.Ex52
public import Sheil.Proofs.ExLimacon
public import Sheil.Proofs.MaxPoint
public import Sheil.Proofs.Factor
public import Sheil.Proofs.GramPSD
public import Sheil.Proofs.PstarDeriv
public import Sheil.Proofs.TrigNote
public import Sheil.Proofs.Fig2Grey
public import Sheil.Proofs.Fig1Example

/-!
# The theorems of the paper

The statements of the paper "Sheil-Small's (1974) covering problem has a positive answer" (Dave Goel),
named by the numbers of the paper. The coefficient bound of Theorem 3.4 is a published theorem. The
theorems that need it have it as the hypothesis `hCoef : CoefHalfMax`.
-/

@[expose] public section

namespace Sheil.Paper

open Sheil Polynomial ComplexConjugate
-- Mathlib's order on ℂ (0 ≤ z iff z is real and ≥ 0), needed by `Matrix.PosSemidef`.
open scoped ComplexOrder

/-! ## Section 1 and the running text of Section 2 -/

/-- Sections 1 and 2: `H*(z) = z^n conj(H(1/z̄))` for `H` of degree at most `n` and `z ≠ 0`. -/
theorem pstar_eval (n : ℕ) (H : ℂ[X]) (hdeg : H.natDegree ≤ n) (z : ℂ) (hz : z ≠ 0) :
    (pstar n H).eval z = z ^ n * conj (H.eval (conj z)⁻¹) := Proofs.pstar_eval_proved n H hdeg z hz

/-- Section 2: `(H*)* = H` for `H` of degree at most `n`. -/
theorem pstar_pstar (n : ℕ) (H : ℂ[X]) (hdeg : H.natDegree ≤ n) : pstar n (pstar n H) = H :=
  Proofs.pstar_pstar_proved n H hdeg

/-- Section 2: `|H*(z)| = |H(z)|` when `|z| = 1`, for `H` of degree at most `n`. -/
theorem pstar_norm_circle (n : ℕ) (H : ℂ[X]) (hdeg : H.natDegree ≤ n) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(pstar n H).eval z‖ = ‖H.eval z‖ := Proofs.pstar_norm_circle_proved n H hdeg z hz

/-- Section 1: every self-inversive polynomial satisfies the definition with `λ = 1` after multiplication by a
constant of modulus 1. Here: `P* = λP` for some `λ` with `|λ| = 1` if and only if `(μP)* = μP` for some `μ` with
`|μ| = 1`. -/
theorem intro_normalize_lambda (n : ℕ) (P : ℂ[X]) :
    (∃ lam : ℂ, ‖lam‖ = 1 ∧ pstar n P = C lam * P) ↔
      ∃ mu : ℂ, ‖mu‖ = 1 ∧ pstar n (C mu * P) = C mu * P := intro_normalize_lambda_proved n P

/-- Section 1: `1 + 3iz + z^2` satisfies `a_{n-k} = ±a_k` but is not self-inversive. -/
theorem intro_ex_three_i :
    polyThreeI.natDegree = 2 ∧ PlusMinusPalindromic 2 polyThreeI ∧ ¬ SelfInversive polyThreeI :=
  intro_ex_three_i_proved

/-- Section 1 and Figure 2: `1 + 4z + z^2` is self-inversive with `M/2 = 3` and `A = 4`, so `M/2` may be smaller
than `A`. -/
theorem intro_ex_four :
    SelfInversive polyFour ∧ maxMod polyFour / 2 = 3 ∧ coefMaxDeg polyFour = 4 := intro_ex_four_proved

/-- Abstract: a non-constant polynomial `P` maps `𝔻` onto a domain, that is, `P(𝔻)` is open and connected. -/
theorem abs_domain (P : ℂ[X]) (hnc : 0 < P.natDegree) : IsOpen (discImage P) ∧ IsConnected (discImage P) :=
  abs_domain_proved P hnc

/-- Abstract and Section 1: `M(P) ≥ 2 A(P)` if and only if `|a_k| ≤ M(P)/2` for every `k`. -/
theorem abs_M_two_A_iff (P : ℂ[X]) :
    2 * coefMaxDeg P ≤ maxMod P ↔ ∀ k ≤ P.natDegree, ‖P.coeff k‖ ≤ maxMod P / 2 := abs_M_two_A_iff_proved P

/-! ## Figure 1 and the classes -/

/-- Lemma 2.1 and the caption of Figure 1: the self-inversive polynomials and the polynomials with
`a_{n-k} = ±a_k` satisfy condition (4), and the polynomials of degree at least 1 with all zeros on the unit circle
are self-inversive. -/
theorem fig1_inclusions :
    (∀ P : ℂ[X], SelfInversive P → Mirror P.natDegree P) ∧
    (∀ P : ℂ[X], PlusMinusPalindromic P.natDegree P → Mirror P.natDegree P) ∧
    (∀ P : ℂ[X], 1 ≤ P.natDegree → ZerosOnCircle P → SelfInversive P) := fig1_inclusions_proved

/-- Polynomials that separate the classes (an addition to the paper). `1 + z^2` is in all three. `z - i` has all
zeros on the circle and is not `a_{n-k} = ±a_k`. `1 + 4z + z^2` is self-inversive and `a_{n-k} = ±a_k`, with not all
zeros on the circle. `z^2 - (5/2) i z - 1` is self-inversive only. `1 + 3iz + z^2` is `a_{n-k} = ±a_k` and not
self-inversive. `1 + z + i z^2` satisfies only condition (4). -/
theorem fig1_regions :
    (SelfInversive polyOnePlusSq ∧ PlusMinusPalindromic 2 polyOnePlusSq ∧ ZerosOnCircle polyOnePlusSq) ∧
    (polyXSubI.natDegree = 1 ∧ ZerosOnCircle polyXSubI ∧ ¬ PlusMinusPalindromic 1 polyXSubI) ∧
    (SelfInversive polyFour ∧ PlusMinusPalindromic 2 polyFour ∧ ¬ ZerosOnCircle polyFour) ∧
    (SelfInversive polySelfInvOnly ∧ ¬ PlusMinusPalindromic 2 polySelfInvOnly ∧ ¬ ZerosOnCircle polySelfInvOnly) ∧
    (PlusMinusPalindromic 2 polyThreeI ∧ ¬ SelfInversive polyThreeI) ∧
    (polyMirrorOnly.natDegree = 2 ∧ Mirror 2 polyMirrorOnly ∧ ¬ SelfInversive polyMirrorOnly ∧
      ¬ PlusMinusPalindromic 2 polyMirrorOnly) := fig1_regions_proved

/-! ## Section 2: Lemma 2.1 and Lemma 2.2 -/

/-- Lemma 2.1(a): the zeros are symmetric under `ζ ↦ 1/ζ̄` if and only if `P* = λP` for some `|λ| = 1`, and then
`conj(a_{n-k}) = λ a_k` for every `k`. -/
theorem lem_2_1_a (n : ℕ) (P : ℂ[X]) (hdeg : P.natDegree = n) (h0 : P.eval 0 ≠ 0) :
    (ZerosSymmConjInv P ↔ ∃ lam : ℂ, ‖lam‖ = 1 ∧ pstar n P = C lam * P) ∧
    ∀ lam : ℂ, pstar n P = C lam * P → ∀ k ≤ n, conj (P.coeff (n - k)) = lam * P.coeff k :=
  lem_2_1_a_proved n P hdeg h0

/-- Lemma 2.1(b): the zeros are symmetric under `ζ ↦ 1/ζ` if and only if `a_{n-k} = ε a_k` for every `k`, with one
`ε ∈ {1, -1}`. -/
theorem lem_2_1_b (n : ℕ) (P : ℂ[X]) (hdeg : P.natDegree = n) (h0 : P.eval 0 ≠ 0) :
    ZerosSymmInv P ↔ PlusMinusPalindromic n P := lem_2_1_b_proved n P hdeg h0

/-- Lemma 2.1: in both cases `|a_k| = |a_{n-k}|` for every `k`. -/
theorem lem_2_1_mirror (n : ℕ) (P : ℂ[X]) (hdeg : P.natDegree = n) (h0 : P.eval 0 ≠ 0)
    (hsym : ZerosSymmConjInv P ∨ ZerosSymmInv P) : Mirror n P := lem_2_1_mirror_proved n P hdeg h0 hsym

/-- Lemma 2.1: every polynomial of degree `n ≥ 1` with all its zeros on the unit circle is self-inversive. -/
theorem lem_2_1_circle (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree) (hz : ZerosOnCircle P) : SelfInversive P :=
  lem_2_1_circle_proved P hdeg hz

/-- Lemma 2.2, Eq. (1): there are `β_1, …, β_n` with `|β_l| ≤ 1`, `H = h_0 ∏ (1 - β̄_l z)` and
`H* = h̄_0 ∏ (z - β_l)`. -/
theorem lem_2_2_factor (n : ℕ) (H : ℂ[X]) (hdeg : H.natDegree ≤ n) (hD : ∀ z ∈ unitDisc, H.eval z ≠ 0) :
    ∃ beta : Fin n → ℂ, (∀ l, ‖beta l‖ ≤ 1) ∧
      (∀ z : ℂ, H.eval z = H.coeff 0 * ∏ l, (1 - conj (beta l) * z)) ∧
      (∀ z : ℂ, (pstar n H).eval z = conj (H.coeff 0) * ∏ l, (z - beta l)) :=
  Proofs.lem_2_2_factor_proved n H hdeg hD

/-- Lemma 2.2(a): `|zH'(z)| ≤ |nH(z) - zH'(z)|` on the unit circle. -/
theorem lem_2_2_a (n : ℕ) (H : ℂ[X]) (hdeg : H.natDegree ≤ n) (hD : ∀ z ∈ unitDisc, H.eval z ≠ 0)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖z * H.derivative.eval z‖ ≤ ‖(n : ℂ) * H.eval z - z * H.derivative.eval z‖ :=
  Proofs.lem_2_2_a_proved n H hdeg hD z hz

/-- Section 2, before Lemma 2.2: on `|z| = 1` part (a) says `|H'(z)| ≤ |(H*)'(z)|`, for `H` of degree at most `n`
with no zero in `𝔻`. -/
theorem lem_2_2_a_pstar (n : ℕ) (H : ℂ[X]) (hdeg : H.natDegree ≤ n) (hD : ∀ z ∈ unitDisc, H.eval z ≠ 0)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖H.derivative.eval z‖ ≤ ‖(pstar n H).derivative.eval z‖ :=
  Proofs.lem_2_2_a_pstar_proved n H hdeg hD z hz

/-- Proof of Lemma 2.2(a): at a zero of `H` the inequality in (a) is an equality (here at every zero, not only on
the circle). -/
theorem lem_2_2_a_zero (n : ℕ) (H : ℂ[X]) (z : ℂ) (hz0 : H.eval z = 0) :
    ‖z * H.derivative.eval z‖ = ‖(n : ℂ) * H.eval z - z * H.derivative.eval z‖ :=
  Proofs.lem_2_2_a_zero_proved n H z hz0

/-- Eq. (3), here for every `β`. -/
theorem eq_one_factor (beta z eta : ℂ) :
    (1 - conj beta * z) * (1 - beta * conj eta) - (z - beta) * (conj eta - conj beta) =
      ((1 - ‖beta‖ ^ 2 : ℝ) : ℂ) * (1 - z * conj eta) := Proofs.eq_one_factor_proved beta z eta

/-- Lemma 2.2(b): `K(z,η) = (H(z) conj H(η) - H*(z) conj H*(η)) / (1 - z η̄) = Σ K_ij z^i η̄^j`, multiplied out for
all `z, η`, and as a quotient where `z η̄ ≠ 1`, and `(K_ij)` is positive semidefinite. -/
theorem lem_2_2_b (n : ℕ) (H : ℂ[X]) (hdeg : H.natDegree ≤ n) (hD : ∀ z ∈ unitDisc, H.eval z ≠ 0) :
    (∀ z eta : ℂ, (1 - z * conj eta) * schurCohnForm n H z eta =
      H.eval z * conj (H.eval eta) - (pstar n H).eval z * conj ((pstar n H).eval eta)) ∧
    (∀ z eta : ℂ, z * conj eta ≠ 1 → schurCohnForm n H z eta =
      (H.eval z * conj (H.eval eta) - (pstar n H).eval z * conj ((pstar n H).eval eta)) / (1 - z * conj eta)) ∧
    (schurCohn n H).PosSemidef := Proofs.lem_2_2_b_proved n H hdeg hD

/-- Addition to Lemma 2.2(b): the identity of `lem_2_2_b` determines the matrix, so `schurCohn` is the coefficient
matrix of `K(z,η)`. There is no hypothesis on the zeros. -/
theorem schurCohn_unique (n : ℕ) (H : ℂ[X]) (hdeg : H.natDegree ≤ n) (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : ∀ z eta : ℂ, (1 - z * conj eta) * (∑ i : Fin n, ∑ j : Fin n, K i j * z ^ (i : ℕ) * conj eta ^ (j : ℕ)) =
      H.eval z * conj (H.eval eta) - (pstar n H).eval z * conj ((pstar n H).eval eta)) :
    K = schurCohn n H := Proofs.schurCohn_unique_proved n H hdeg K hK

/-- Lemma 2.2(c), Eq. (2). No hypothesis on the zeros is needed. -/
theorem lem_2_2_c (n : ℕ) (H : ℂ[X]) (j : Fin n) :
    schurCohn n H j j = ∑ r ∈ Finset.range ((j : ℕ) + 1), ((‖H.coeff r‖ ^ 2 - ‖H.coeff (n - r)‖ ^ 2 : ℝ) : ℂ) ∧
    schurCohn n H ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j =
      H.coeff 0 * conj (H.coeff j) - conj (H.coeff n) * H.coeff (n - j) := Proofs.lem_2_2_c_proved n H j

/-! ## Section 3 -/

/-- Section 1: the maximum `M(P)` is attained on the unit circle. -/
theorem exists_max_circle (P : ℂ[X]) : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖P.eval ζ‖ = maxMod P :=
  Proofs.exists_max_circle_proved P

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
    ((∃ c : ℂ, Metric.ball c (coefMaxDeg P) ⊆ discImage P) ↔ 2 * coefMaxDeg P ≤ maxMod P) :=
  Proofs.thm_3_1_proved P hdeg hz ζ hζ hM

/-- Lemma 3.2. It also covers polynomials of degree less than `n`. -/
theorem lem_3_2 (n : ℕ) (hn : 1 ≤ n) (f : ℂ[X]) (hdeg : f.natDegree ≤ n) (z0 : ℂ) (hz0 : ‖z0‖ = 1)
    (hf' : f.derivative.eval z0 ≠ 0) :
    Metric.ball (f.eval z0 - z0 * f.derivative.eval z0 / n) (‖f.derivative.eval z0‖ / n) ⊆ discImage f :=
  Proofs.lem_3_2_proved n hn f hdeg z0 hz0 hf'

/-- Addition to Lemma 3.2: the closed disc of Lemma 3.2 lies in the image of the closed unit disc (the closed form of
de Bruijn's theorem). -/
theorem lem_3_2_closed (n : ℕ) (hn : 1 ≤ n) (f : ℂ[X]) (hdeg : f.natDegree ≤ n) (z0 : ℂ) (hz0 : ‖z0‖ = 1)
    (hf' : f.derivative.eval z0 ≠ 0) :
    Metric.closedBall (f.eval z0 - z0 * f.derivative.eval z0 / n) (‖f.derivative.eval z0‖ / n) ⊆
      (fun z => f.eval z) '' Metric.closedBall (0 : ℂ) 1 := Proofs.lem_3_2_closed_proved n hn f hdeg z0 hz0 hf'

/-- Proposition 3.3: at a point `ζ` of maximum modulus `ζF'(ζ) = (n/2) F(ζ)`, `F'(ζ) ≠ 0`, and `F(𝔻)` contains the
open disc with centre `F(ζ)/2` and radius `M(F)/2`. -/
theorem prop_3_3 (n : ℕ) (F : ℂ[X]) (hdeg : F.natDegree ≤ n) (hnc : 0 < F.natDegree) (lam : ℂ) (hlam : ‖lam‖ = 1)
    (hF : pstar n F = C lam * F) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (hM : ‖F.eval ζ‖ = maxMod F) :
    ζ * F.derivative.eval ζ = ((n : ℂ) / 2) * F.eval ζ ∧ F.derivative.eval ζ ≠ 0 ∧
    Metric.ball (F.eval ζ / 2) (maxMod F / 2) ⊆ discImage F :=
  Proofs.prop_3_3_proved n F hdeg hnc lam hlam hF ζ hζ hM

/-- Theorem 3.4, the published coefficient bound, written with `maxMod` and `ZerosOnCircle`. It is not proved here: it
is the hypothesis `hCoef`. -/
theorem thm_3_4 (hCoef : CoefHalfMax) (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree) (hz : ZerosOnCircle P) :
    ∀ k ≤ P.natDegree, ‖P.coeff k‖ ≤ maxMod P / 2 := hCoef P hdeg hz

/-- The text after Theorem 3.4, with `n = 2m`. For `P` of degree `2m ≥ 2` with all zeros on the unit circle:
by Lemma 2.1 `P* = λP` with `|λ| = 1`. For every such `λ`, `Q(θ) = e^{-imθ} P(e^{iθ})` (`= trigT 1 m P θ`) satisfies
`conj Q = λ Q` for real `θ`. A `c` with `c^2 = λ` exists, and for every such `c`, `T = cQ` (`= trigT c m P`) has
`|c| = 1`, is real on the real line, and is the trigonometric polynomial `Σ_{j=0}^{2m} c a_j e^{i(j-m)θ}` (all complex
`θ`) of exact degree `m` (top coefficient `c a_n ≠ 0`). Its zeros: `P` has `2m` zeros counted with multiplicity,
`T(θ) = 0` if and only if `P(e^{iθ}) = 0` (complex `θ`), every zero `θ` of `T` is real, and `t ↦ e^{it}` maps the zeros
of `T` in the period `[0, 2π)` one-to-one onto the zeros of `P`. Moreover `sup |T| = M(P)`, the constant term
`(1/2π) ∫_0^{2π} T` is `c a_{n/2}`, and `|a_m| ≤ M(P)/2` if and only if `|c a_m| ≤ (1/2) sup |T|`. -/
theorem coef_note_trig (P : ℂ[X]) (m : ℕ) (hm : 1 ≤ m) (hdeg : P.natDegree = 2 * m) (hz : ZerosOnCircle P) :
    (∃ lam : ℂ, ‖lam‖ = 1 ∧ pstar (2 * m) P = C lam * P) ∧
    ∀ lam : ℂ, pstar (2 * m) P = C lam * P →
      (∀ θ : ℝ, conj (trigT 1 m P θ) = lam * trigT 1 m P θ) ∧
      (∃ c : ℂ, c ^ 2 = lam) ∧
      ∀ c : ℂ, c ^ 2 = lam →
        ‖c‖ = 1 ∧ (∀ θ : ℝ, (trigT c m P θ).im = 0) ∧
        (∀ θ : ℂ, trigT c m P θ =
          ∑ j ∈ Finset.range (2 * m + 1), c * P.coeff j * Complex.exp (((j : ℂ) - m) * θ * Complex.I)) ∧
        c * P.coeff (2 * m) ≠ 0 ∧
        P.roots.card = 2 * m ∧
        (∀ θ : ℂ, trigT c m P θ = 0 ↔ P.IsRoot (Complex.exp (θ * Complex.I))) ∧
        (∀ θ : ℂ, trigT c m P θ = 0 → θ.im = 0) ∧
        Set.BijOn (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
          {t : ℝ | t ∈ Set.Ico 0 (2 * Real.pi) ∧ trigT c m P t = 0} {z : ℂ | P.IsRoot z} ∧
        sSup (Set.range (fun θ : ℝ => ‖trigT c m P θ‖)) = maxMod P ∧
        (1 / (2 * Real.pi) : ℂ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), trigT c m P θ) = c * P.coeff m ∧
        (‖P.coeff m‖ ≤ maxMod P / 2 ↔
          ‖c * P.coeff m‖ ≤ sSup (Set.range (fun θ : ℝ => ‖trigT c m P θ‖)) / 2) :=
  Proofs.coef_note_trig_proved P m hm hdeg hz

/-- Corollary 3.5, from Theorem 3.1 and the published coefficient bound `hCoef`: if `P` has degree at least 1 and all
its zeros on the unit circle, then `P(𝔻)` contains an open disc of radius `A(P)`. -/
theorem cor_3_5 (hCoef : CoefHalfMax) (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree) (hz : ZerosOnCircle P) :
    ∃ c : ℂ, Metric.ball c (coefMaxDeg P) ⊆ discImage P := cor_3_5_of hCoef thm_3_1 P hdeg hz

/-! ## Section 4: Theorem 4.1, the steps of its proof, Remark 4.2 -/

/-- Theorem 4.1 (the covering theorem), with the published coefficient bound of Theorem 3.4 as the
hypothesis `hCoef`. Let `n ≥ 1`, and let `P` be a polynomial of degree at most `n` that is not
constant, with `|a_k| = |a_{n-k}|` for `0 ≤ k ≤ n`. Then `P(𝔻)` contains an open disc of radius
`A = max_{0 ≤ k ≤ n} |a_k|`. -/
theorem thm_4_1 (hCoef : CoefHalfMax) (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hdeg : P.natDegree ≤ n)
    (hnc : 0 < P.natDegree) (hmir : Mirror n P) :
    ∃ c : ℂ, Metric.ball c (coefMax n P) ⊆ discImage P :=
  thm_4_1_of (fun m H hd hD => (lem_2_2_b m H hd hD).2.2) (cor_3_5 hCoef) n hn P hdeg hnc hmir

/-- Theorem 4.1, Case 1 (`a_0 = 0`) of the proof. -/
theorem thm_4_1_case1 (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hdeg : P.natDegree ≤ n) (hnc : 0 < P.natDegree)
    (hmir : Mirror n P) (h0 : P.coeff 0 = 0) :
    P.coeff n = 0 ∧ 2 ≤ n ∧ (∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ ‖P.coeff j‖ = coefMax n P) ∧
    (∀ w ∉ discImage P, w ≠ 0 ∧ coefMax n P ≤ ‖w‖) ∧ Metric.ball 0 (coefMax n P) ⊆ discImage P :=
  thm_4_1_case1_of (fun m H hd hD => (lem_2_2_b m H hd hD).2.2) n hn P hdeg hnc hmir h0

/-- Theorem 4.1, Case 2 of the proof, the normalization: `a_n ≠ 0`, `P` has degree `n`, and for `|α| = 1` with
`α^n = a_0/a_n` the polynomial `Q(z) = P(αz)/a_0` has `q_0 = q_n = 1`, degree at most `n`, condition (4),
`Q(𝔻) = P(𝔻)/a_0`, and `A(Q) = A/|a_0| ≥ 1`. -/
theorem thm_4_1_normalize (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hdeg : P.natDegree ≤ n) (hmir : Mirror n P)
    (h0 : P.coeff 0 ≠ 0) :
    P.coeff n ≠ 0 ∧ P.natDegree = n ∧
    (∃ alpha : ℂ, ‖alpha‖ = 1 ∧ alpha ^ n = P.coeff 0 / P.coeff n) ∧
    ∀ alpha : ℂ, ‖alpha‖ = 1 → alpha ^ n = P.coeff 0 / P.coeff n →
      (normalizeAt P alpha).coeff 0 = 1 ∧ (normalizeAt P alpha).coeff n = 1 ∧
      (normalizeAt P alpha).natDegree ≤ n ∧ Mirror n (normalizeAt P alpha) ∧
      discImage (normalizeAt P alpha) = (fun w => w / P.coeff 0) '' discImage P ∧
      coefMax n (normalizeAt P alpha) = coefMax n P / ‖P.coeff 0‖ ∧ 1 ≤ coefMax n (normalizeAt P alpha) :=
  thm_4_1_normalize_of n hn P hdeg hmir h0

/-- Theorem 4.1, Case 2 of the proof (`a_0 = a_n = 1`): every diagonal entry of the Schur-Cohn matrix of
`H = P - w` equals `d = |1 - w|^2 - 1`, every omitted `w` has `|w - 1| ≥ 1`, and if `A = 1`, then `D(1,1) ⊆ P(𝔻)`. -/
theorem thm_4_1_case2_diag (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hdeg : P.natDegree ≤ n) (hmir : Mirror n P)
    (h0 : P.coeff 0 = 1) (hn1 : P.coeff n = 1) :
    (∀ w : ℂ, ∀ j : Fin n, schurCohn n (P - C w) j j = ((‖1 - w‖ ^ 2 - 1 : ℝ) : ℂ)) ∧
    (∀ w ∉ discImage P, 1 ≤ ‖w - 1‖) ∧
    (coefMax n P = 1 → Metric.ball 1 1 ⊆ discImage P) :=
  thm_4_1_case2_diag_of (fun m H hd hD => (lem_2_2_b m H hd hD).2.2) n hn P hdeg hmir h0 hn1

/-- Section 1, the idea of the proof: with `a_0 = a_n = 1`, every omitted `w` has `|1-w|^2 - 1 ≥ 0` and
`|1-w| ≥ 1`, and `D(1,1) ⊆ P(𝔻)` for every `A`. -/
theorem sketch_disc_one (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hdeg : P.natDegree ≤ n) (hmir : Mirror n P)
    (h0 : P.coeff 0 = 1) (hn1 : P.coeff n = 1) :
    (∀ w ∉ discImage P, 0 ≤ ‖1 - w‖ ^ 2 - 1 ∧ 1 ≤ ‖1 - w‖) ∧ Metric.ball 1 1 ⊆ discImage P :=
  sketch_disc_one_of (fun m H hd hD => (lem_2_2_b m H hd hD).2.2) n hn P hdeg hmir h0 hn1

/-- Eq. (5): if `A > 1` (with `a_0 = a_n = 1`), then `A` is attained at some `1 ≤ j ≤ n-1`. For every such `j`,
`E = a_{n-j}/conj(a_j)` has `|E| = 1` (and does not depend on `w`), and every omitted `w` satisfies
`A |u + E| ≤ |u|^2 - 1` with `u = w - 1`. -/
theorem eq_minor (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hdeg : P.natDegree ≤ n) (hmir : Mirror n P)
    (h0 : P.coeff 0 = 1) (hn1 : P.coeff n = 1) (hA : 1 < coefMax n P) :
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ n - 1 ∧ ‖P.coeff j‖ = coefMax n P) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 → ‖P.coeff j‖ = coefMax n P →
      ‖P.coeff (n - j) / conj (P.coeff j)‖ = 1 ∧
      ∀ w ∉ discImage P,
        coefMax n P * ‖(w - 1) + P.coeff (n - j) / conj (P.coeff j)‖ ≤ ‖w - 1‖ ^ 2 - 1 :=
  eq_minor_of (fun m H hd hD => (lem_2_2_b m H hd hD).2.2) n hn P hdeg hmir h0 hn1 hA

/-- Eq. (6): `D(1+E, A) \ {w_*} ⊆ P(𝔻)` with `w_* = 1 - E`. -/
theorem eq_punctured (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hdeg : P.natDegree ≤ n) (hmir : Mirror n P)
    (h0 : P.coeff 0 = 1) (hn1 : P.coeff n = 1) (hA : 1 < coefMax n P) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (hjA : ‖P.coeff j‖ = coefMax n P) :
    Metric.ball (1 + P.coeff (n - j) / conj (P.coeff j)) (coefMax n P) \
      {1 - P.coeff (n - j) / conj (P.coeff j)} ⊆ discImage P :=
  eq_punctured_of (fun m H hd hD => (lem_2_2_b m H hd hD).2.2) n hn P hdeg hmir h0 hn1 hA j hj1 hjn hjA

/-- Theorem 4.1, Case 2 of the proof: if `w_* = 1 - E` is omitted, then `S = P - w_*` has degree `n`, constant term `E`,
leading coefficient 1, all zeros on the unit circle, `A(S) = A`, and `P(𝔻) = S(𝔻) + w_*`. -/
theorem thm_4_1_wstar (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hdeg : P.natDegree ≤ n) (hmir : Mirror n P)
    (h0 : P.coeff 0 = 1) (hn1 : P.coeff n = 1) (hA : 1 < coefMax n P) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (hjA : ‖P.coeff j‖ = coefMax n P)
    (hw : 1 - P.coeff (n - j) / conj (P.coeff j) ∉ discImage P) :
    (P - C (1 - P.coeff (n - j) / conj (P.coeff j))).natDegree = n ∧
    (P - C (1 - P.coeff (n - j) / conj (P.coeff j))).coeff 0 = P.coeff (n - j) / conj (P.coeff j) ∧
    (P - C (1 - P.coeff (n - j) / conj (P.coeff j))).coeff n = 1 ∧
    ZerosOnCircle (P - C (1 - P.coeff (n - j) / conj (P.coeff j))) ∧
    coefMaxDeg (P - C (1 - P.coeff (n - j) / conj (P.coeff j))) = coefMax n P ∧
    discImage P = (fun w => w + (1 - P.coeff (n - j) / conj (P.coeff j))) ''
      discImage (P - C (1 - P.coeff (n - j) / conj (P.coeff j))) :=
  thm_4_1_wstar_of (fun m H hd hD => (lem_2_2_b m H hd hD).2.2) n hn P hdeg hmir h0 hn1 hA j hj1 hjn hjA hw

/-- Remark 4.2: `|w_* - (1+E)| = 2`, so `w_*` lies in `D(1+E, A)` only when `A > 2`. -/
theorem rem_4_2_dist (E : ℂ) (hE : ‖E‖ = 1) (A : ℝ) :
    ‖(1 - E) - (1 + E)‖ = 2 ∧ ((1 - E) ∈ Metric.ball (1 + E) A ↔ 2 < A) := rem_4_2_dist_of E hE A

/-- Remark 4.2: without the coefficient bound of Theorem 3.4, Theorem 4.1 holds when `a_0 = 0` or
`A ≤ 2|a_0|`. -/
theorem rem_4_2_no_coef (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hdeg : P.natDegree ≤ n) (hnc : 0 < P.natDegree)
    (hmir : Mirror n P) (hsmall : P.coeff 0 = 0 ∨ coefMax n P ≤ 2 * ‖P.coeff 0‖) :
    ∃ c : ℂ, Metric.ball c (coefMax n P) ⊆ discImage P :=
  rem_4_2_no_coef_of (fun m H hd hD => (lem_2_2_b m H hd hD).2.2) n hn P hdeg hnc hmir hsmall

/-- Remark 4.2: without the coefficient bound of Theorem 3.4, for the normalized `P`, `D(1+E,A) ⊆ P(𝔻)` when `w_*` is
taken. -/
theorem rem_4_2_wstar_taken (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hdeg : P.natDegree ≤ n) (hmir : Mirror n P)
    (h0 : P.coeff 0 = 1) (hn1 : P.coeff n = 1) (hA : 1 < coefMax n P) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (hjA : ‖P.coeff j‖ = coefMax n P)
    (hw : 1 - P.coeff (n - j) / conj (P.coeff j) ∈ discImage P) :
    Metric.ball (1 + P.coeff (n - j) / conj (P.coeff j)) (coefMax n P) ⊆ discImage P :=
  rem_4_2_wstar_taken_of (fun m H hd hD => (lem_2_2_b m H hd hD).2.2) n hn P hdeg hmir h0 hn1 hA j hj1 hjn
    hjA hw

/-- Remark 4.2: if `A` is attained at some index `j ≠ n/2`, then Theorem 4.1 follows from the coefficient bound for
`k ≠ n/2` alone (the hypothesis `hOR`, which is Theorem 3 of O'Hara and Rodriguez and Theorem 3 of Saff and
Sheil-Small). -/
theorem rem_4_2_off_middle
    (hOR : ∀ Q : ℂ[X], 1 ≤ Q.natDegree → ZerosOnCircle Q →
      ∀ k ≤ Q.natDegree, 2 * k ≠ Q.natDegree → ‖Q.coeff k‖ ≤ maxMod Q / 2)
    (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hdeg : P.natDegree ≤ n) (hnc : 0 < P.natDegree) (hmir : Mirror n P)
    (hj : ∃ j ≤ n, 2 * j ≠ n ∧ ‖P.coeff j‖ = coefMax n P) :
    ∃ c : ℂ, Metric.ball c (coefMax n P) ⊆ discImage P :=
  rem_4_2_off_middle_of (fun m H hd hD => (lem_2_2_b m H hd hD).2.2) thm_3_1 hOR n hn P hdeg hnc hmir hj

/-- Remark 4.2: the middle case is not needed unless `n` is even and `|a_{n/2}|` is strictly larger than every other
`|a_k|` (the first two of the four conditions of `rem_4_2_middle_used_only`). -/
theorem rem_4_2_middle_only
    (hOR : ∀ Q : ℂ[X], 1 ≤ Q.natDegree → ZerosOnCircle Q →
      ∀ k ≤ Q.natDegree, 2 * k ≠ Q.natDegree → ‖Q.coeff k‖ ≤ maxMod Q / 2)
    (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hdeg : P.natDegree ≤ n) (hnc : 0 < P.natDegree) (hmir : Mirror n P)
    (hnot : ¬ (Even n ∧ ∀ k ≤ n, k ≠ n / 2 → ‖P.coeff k‖ < ‖P.coeff (n / 2)‖)) :
    ∃ c : ℂ, Metric.ball c (coefMax n P) ⊆ discImage P :=
  rem_4_2_middle_only_of (fun m H hd hD => (lem_2_2_b m H hd hD).2.2) thm_3_1 hOR n hn P hdeg hnc hmir hnot

/-- Remark 4.2: the middle case of Theorem 3.4 is used only when `n` is even, `|a_{n/2}|` is strictly larger than every
other `|a_k|` and than `2|a_0|`, and `w_*` is omitted. Unless all of this holds, Theorem 4.1 follows from the bound for
`k ≠ n/2` alone (the hypothesis `hOR`). `w_*` is `1 - E` for the normalized `Q = P(αz)/a_0` and `j = n/2`, and
"`w_*` is omitted" is stated for every admissible `α` (with `a_0 ≠ 0`, because Case 1 has no `w_*`). -/
theorem rem_4_2_middle_used_only
    (hOR : ∀ Q : ℂ[X], 1 ≤ Q.natDegree → ZerosOnCircle Q →
      ∀ k ≤ Q.natDegree, 2 * k ≠ Q.natDegree → ‖Q.coeff k‖ ≤ maxMod Q / 2)
    (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hdeg : P.natDegree ≤ n) (hnc : 0 < P.natDegree) (hmir : Mirror n P)
    (hnot : ¬ (Even n ∧ (∀ k ≤ n, k ≠ n / 2 → ‖P.coeff k‖ < ‖P.coeff (n / 2)‖) ∧
      2 * ‖P.coeff 0‖ < ‖P.coeff (n / 2)‖ ∧ P.coeff 0 ≠ 0 ∧
      ∀ alpha : ℂ, ‖alpha‖ = 1 → alpha ^ n = P.coeff 0 / P.coeff n →
        1 - (normalizeAt P alpha).coeff (n - n / 2) / conj ((normalizeAt P alpha).coeff (n / 2)) ∉
          discImage (normalizeAt P alpha))) :
    ∃ c : ℂ, Metric.ball c (coefMax n P) ⊆ discImage P :=
  rem_4_2_middle_used_only_of (fun m H hd hD => (lem_2_2_b m H hd hD).2.2) thm_3_1 hOR n hn P hdeg hnc hmir hnot

/-- Remark 4.2: for polynomials with all zeros on the unit circle the covering statement is equivalent to the coefficient
bound of Theorem 3.4, and, given the cases `k ≠ n/2`, to the middle case. -/
theorem rem_4_2_equiv (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree) (hz : ZerosOnCircle P) :
    ((∃ c : ℂ, Metric.ball c (coefMaxDeg P) ⊆ discImage P) ↔
      ∀ k ≤ P.natDegree, ‖P.coeff k‖ ≤ maxMod P / 2) ∧
    ((∀ k ≤ P.natDegree, 2 * k ≠ P.natDegree → ‖P.coeff k‖ ≤ maxMod P / 2) →
      ((∃ c : ℂ, Metric.ball c (coefMaxDeg P) ⊆ discImage P) ↔
        ∀ k : ℕ, 2 * k = P.natDegree → ‖P.coeff k‖ ≤ maxMod P / 2)) := rem_4_2_equiv_of thm_3_1 P hdeg hz

/-! ## Section 5 and Figure 2 -/

/-- Example 5.1. Let `n ≥ 1` and `P(z) = 1 + z^n`. Then `|a_k| = |a_{n-k}|` for `0 ≤ k ≤ n`, the
degree of `P` is `n`, `A(P) = 1`, and `P(𝔻)` is the open disc with centre 1 and radius 1. Every open
disc in `P(𝔻)` has radius at most 1, and no closed disc of radius 1 lies in `P(𝔻)`. So in
Theorem 4.1 the radius cannot be increased, and "open" cannot be replaced by "closed". -/
theorem ex_5_1 (n : ℕ) (hn : 1 ≤ n) :
    Mirror n (polyOnePlusPow n) ∧ (polyOnePlusPow n).natDegree = n ∧
    coefMaxDeg (polyOnePlusPow n) = 1 ∧
    discImage (polyOnePlusPow n) = Metric.ball 1 1 ∧
    (∀ c : ℂ, ∀ r : ℝ, Metric.ball c r ⊆ discImage (polyOnePlusPow n) → r ≤ 1) ∧
    (∀ c : ℂ, ¬ Metric.closedBall c 1 ⊆ discImage (polyOnePlusPow n)) :=
  ex_5_1_proved n hn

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
    (∃ z ∈ unitDisc, (polyLimacon a m).eval z = 0) :=
  ex_5_2_of (fun m H hd hD => (lem_2_2_b m H hd hD).2.2) a ha m hm

/-- Figure 2, left: `(1+z)^2` maps the circle onto the cardioid `ρ = 2 + 2 cos ψ`, `P(𝔻)` is the region that it bounds
(`0 < ρ < 2 + 2 cos ψ`, `w = ρ e^{iψ}`), all zeros lie on the circle, `M = 4`, `A = 2`, and the largest disc inside is
`D(2,2)` (radius `M/2 = A`, and no other disc of radius 2 lies inside). -/
theorem fig2_cardioid :
    (∀ ψ : ℝ, polyCardioid.eval (Complex.exp (ψ * Complex.I)) =
      ((2 + 2 * Real.cos ψ : ℝ) : ℂ) * Complex.exp (ψ * Complex.I)) ∧
    discImage polyCardioid = {w : ℂ | w ≠ 0 ∧ ‖w‖ < 2 + 2 * Real.cos (Complex.arg w)} ∧
    ZerosOnCircle polyCardioid ∧ maxMod polyCardioid = 4 ∧ coefMaxDeg polyCardioid = 2 ∧
    Metric.ball 2 2 ⊆ discImage polyCardioid ∧
    (∀ c : ℂ, ∀ r : ℝ, Metric.ball c r ⊆ discImage polyCardioid → r ≤ 2 ∧ (r = 2 → c = 2)) :=
  fig2_cardioid_proved

/-- Figure 2, right: `1 + 4z + z^2` maps the circle onto the limaçon `ρ = 4 + 2 cos ψ`, `P(𝔻)` is the region that it
bounds (`ρ < 4 + 2 cos ψ`), it lies in the strip `-2 < Re w < 6`, the disc `D(2,4)` lies in it and has the largest
possible radius `A = 4`, `M = 6`, and the grey disc `D(3,3)` of radius `M/2` lies in `P(𝔻)`. -/
theorem fig2_limacon :
    (∀ ψ : ℝ, polyFour.eval (Complex.exp (ψ * Complex.I)) =
      ((4 + 2 * Real.cos ψ : ℝ) : ℂ) * Complex.exp (ψ * Complex.I)) ∧
    discImage polyFour = {w : ℂ | ‖w‖ < 4 + 2 * Real.cos (Complex.arg w)} ∧
    (∀ w ∈ discImage polyFour, -2 < w.re ∧ w.re < 6) ∧
    coefMaxDeg polyFour = 4 ∧ Metric.ball 2 4 ⊆ discImage polyFour ∧
    (∀ c : ℂ, ∀ r : ℝ, Metric.ball c r ⊆ discImage polyFour → r ≤ 4) ∧
    maxMod polyFour = 6 ∧ Metric.ball 3 3 ⊆ discImage polyFour := fig2_limacon_full_proved

/-! ## The abstract and Section 1: consequences of Theorems 3.1 and 4.1 -/

/-- The answer to Sheil-Small's question (abstract and Section 1), with the published coefficient
bound of Theorem 3.4 as the hypothesis `hCoef`: if `P` is self-inversive, that is, of degree at
least 1 with `P* = λ P` for a constant `λ` with `|λ| = 1`, then `P(𝔻)` contains an open disc of
radius `A(P)`. -/
theorem abs_self_inversive (hCoef : CoefHalfMax) (P : ℂ[X]) (hP : SelfInversive P) :
    ∃ c : ℂ, Metric.ball c (coefMaxDeg P) ⊆ discImage P :=
  abs_self_inversive_of (thm_4_1 hCoef) P hP

/-- The same answer in terms of the zeros (Section 1), with the published coefficient bound of
Theorem 3.4 as the hypothesis `hCoef`: if `P` has degree at least 1, `P(0) ≠ 0`, and the zeros of
`P` are symmetric under `ζ ↦ 1/ζ̄`, with multiplicities, then `P(𝔻)` contains an open disc of
radius `A(P)`. -/
theorem abs_zeros_conj_inv (hCoef : CoefHalfMax) (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree)
    (h0 : P.eval 0 ≠ 0) (hsym : ZerosSymmConjInv P) :
    ∃ c : ℂ, Metric.ball c (coefMaxDeg P) ⊆ discImage P :=
  abs_zeros_conj_inv_of (thm_4_1 hCoef) P hdeg h0 hsym

/-- The answer for the definition that is printed in Problem 4.24 (abstract and Section 1), with the
published coefficient bound of Theorem 3.4 as the hypothesis `hCoef`: if `P` has degree at least 1,
`P(0) ≠ 0`, and the zeros of `P` are symmetric under `ζ ↦ 1/ζ`, with multiplicities, then `P(𝔻)`
contains an open disc of radius `A(P)`. -/
theorem abs_zeros_inv (hCoef : CoefHalfMax) (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree)
    (h0 : P.eval 0 ≠ 0) (hsym : ZerosSymmInv P) :
    ∃ c : ℂ, Metric.ball c (coefMaxDeg P) ⊆ discImage P :=
  abs_zeros_inv_of (thm_4_1 hCoef) P hdeg h0 hsym

/-- Section 1, the definition of Problem 4.24 in terms of the coefficients: if `P` has degree at least 1 and
`a_{n-k} = ±a_k` with one sign, then `P(𝔻)` contains an open disc of radius `A(P)`, given the coefficient bound
`hCoef`. -/
theorem abs_plus_minus (hCoef : CoefHalfMax) (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree) (hP : PlusMinusPalindromic P.natDegree P) :
    ∃ c : ℂ, Metric.ball c (coefMaxDeg P) ⊆ discImage P := abs_plus_minus_of (thm_4_1 hCoef) P hdeg hP

/-- Section 1: by Theorem 3.1, a positive answer for self-inversive polynomials implies the inequality `M ≥ 2A` for
polynomials with all zeros on the unit circle. The hypothesis is the covering statement for the polynomials with all
zeros on the circle only (a part of the self-inversive ones), and the conclusion has the form of Theorem 3.4. -/
theorem intro_covering_implies_coef
    (hcov : ∀ Q : ℂ[X], 1 ≤ Q.natDegree → ZerosOnCircle Q → ∃ c : ℂ, Metric.ball c (coefMaxDeg Q) ⊆ discImage Q) :
    ∀ P : ℂ[X], 1 ≤ P.natDegree → ZerosOnCircle P → ∀ k ≤ P.natDegree, ‖P.coeff k‖ ≤ maxMod P / 2 :=
  intro_covering_implies_coef_of thm_3_1 hcov

/-- Figure 1: `1 + z + 5z^2 + z^3 + z^4` is self-inversive, `A = 5`, its zeros lie off the unit circle, and, given the
coefficient bound `hCoef`, `P(𝔻)` contains an open disc of radius 5 (Theorem 4.1). -/
theorem fig1_example (hCoef : CoefHalfMax) :
    SelfInversive polyFive ∧ coefMaxDeg polyFive = 5 ∧ (∀ z : ℂ, polyFive.IsRoot z → ‖z‖ ≠ 1) ∧
      ∃ c : ℂ, Metric.ball c 5 ⊆ discImage polyFive := fig1_example_of (thm_4_1 hCoef)

end Sheil.Paper
