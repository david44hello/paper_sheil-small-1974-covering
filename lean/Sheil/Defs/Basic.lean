/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Sheil.Core

/-!
# Further definitions

The definitions that only the proofs and the other theorems of the paper use: the normalization of
Theorem 4.1, the condition `a_{n-k} = ±a_k`, the Schur-Cohn matrix and the trigonometric form.
-/

@[expose] public section

namespace Sheil

open Polynomial ComplexConjugate

/-- The normalization `P(αz)/a_0` in Case 2 of the proof of Theorem 4.1. -/
noncomputable def normalizeAt (P : ℂ[X]) (alpha : ℂ) : ℂ[X] :=
  C (P.coeff 0)⁻¹ * P.comp (C alpha * X)

/-- The coefficients satisfy `a_{n-k} = ε a_k` for every `k ≤ n`, with one `ε ∈ {1, -1}` for all `k`
(Section 1 and Lemma 2.1(b)). -/
def PlusMinusPalindromic (n : ℕ) (P : ℂ[X]) : Prop :=
  ∃ eps : ℂ, (eps = 1 ∨ eps = -1) ∧ ∀ k ≤ n, P.coeff (n - k) = eps * P.coeff k

/-- The Schur-Cohn matrix `(K_{ij})_{0 ≤ i,j ≤ n-1}` of Lemma 2.2(b), by the explicit formula
`K_{ij} = Σ_{r=0}^{min(i,j)} (h_{i-r} conj(h_{j-r}) - conj(h_{n-i+r}) h_{n-j+r})`. This is the solution of the
recursion `K_{ij} - K_{i-1,j-1} = h_i conj(h_j) - conj(h_{n-i}) h_{n-j}` in the proof of Lemma 2.2(c). The theorem
`lem_2_2_b` proves that it is the coefficient matrix of
`K(z,η) = (H(z) conj H(η) - H*(z) conj H*(η)) / (1 - z η̄)`. -/
noncomputable def schurCohn (n : ℕ) (H : ℂ[X]) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ∑ r ∈ Finset.range (min (i : ℕ) j + 1),
    (H.coeff (i - r) * conj (H.coeff (j - r)) - conj (H.coeff (n - i + r)) * H.coeff (n - j + r))

/-- The double sum `Σ_{i,j=0}^{n-1} K_{ij} z^i η̄^j` of Lemma 2.2(b). -/
noncomputable def schurCohnForm (n : ℕ) (H : ℂ[X]) (z eta : ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, schurCohn n H i j * z ^ (i : ℕ) * conj eta ^ (j : ℕ)

/-- The function `T_c(θ) = c e^{-imθ} P(e^{iθ})` of the text after Theorem 3.4, with `m = n/2`, for complex `θ`.
With `c = 1` it is the function `Q(θ) = e^{-imθ} P(e^{iθ})` of the paper, and `T = cQ` is `trigT c`. -/
noncomputable def trigT (c : ℂ) (m : ℕ) (P : ℂ[X]) (θ : ℂ) : ℂ :=
  c * Complex.exp (-(m : ℂ) * θ * Complex.I) * P.eval (Complex.exp (θ * Complex.I))

end Sheil
