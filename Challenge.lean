module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# Disproof of Lazzaro–Wakefield–Weiss Conjecture 4.7 and Exact Rank Threshold for `χ_M^2(t, t)` Log-Concavity

This challenge formalizes finite matroids via the standard Whitney–Oxley rank axioms and defines
the diagonal second chain characteristic polynomial `χ_M^2(t, t)` literally from Definition 1.1 of
Lazzaro, Wakefield, and Weiss (*"Chain characteristic polynomials of matroids"*, `arXiv:2508.04789`):
`χ_M^2(t, t) = ∑_{A₁ ⊆ A₂ ⊆ E} (-1)^{|A₁| + |A₂|} t^{(rk(M) - rk(A₁)) + (rk(M) - rk(A₂))}`.

It states:
1. Calibration on `U_{2, 3}`: `χ_{U_{2,3}}^2(t, t) = 1 - 3t + 5t^2 - 3t^3 + t^4`.
2. **Theorem 1 (Exact Lower Rank Threshold):** For every finite matroid `M` of rank `r ≤ 3`,
   `χ_M^2(t, t)` has strictly alternating nonzero coefficients of degrees `0, ..., 2r`, vanishes
   above degree `2r`, and is logarithmically concave everywhere (strictly for `2 ≤ r ≤ 3`).
3. **Theorem 2 (Disproof of Conjecture 4.7 at Minimal Rank `4`):** Existence of a finite, simple,
   3-connected rank-4 matroid whose `χ_M^2(t, t)` has strictly alternating coefficients of degrees
   `0, ..., 8` violating log-concavity at degree `2` (`c_6^2 < c_5 * c_7`), and arbitrarily large
   3-connected rank-4 counterexamples with `C * c_6^2 < c_5 * c_7` for every `C : ℕ`.
4. **Theorem 3 (Failure in Every Rank `r ≥ 4`):** For every `r ≥ 4` and `C : ℕ`, existence of a
   finite simple rank-`r` matroid whose `χ_M^2(t, t)` has strictly alternating coefficients of
   degrees `0, ..., 2r` with `C * (coeff 2)^2 < (coeff 1) * (coeff 3)`.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace LwwConj47

/-- A finite matroid on a finite ground set `α`, specified by the three standard Whitney–Oxley
rank axioms. -/
structure FinMatroid (α : Type*) [Fintype α] [DecidableEq α] where
  /-- The rank function on subsets of the ground set. -/
  rk : Finset α → ℕ
  /-- Subcardinality: the rank of any subset is at most its cardinality. -/
  rk_le_card : ∀ A : Finset α, rk A ≤ A.card
  /-- Monotonicity: larger subsets have at least as large rank. -/
  rk_mono : ∀ ⦃A B : Finset α⦄, A ⊆ B → rk A ≤ rk B
  /-- Submodularity: `rk(A ∪ B) + rk(A ∩ B) ≤ rk(A) + rk(B)`. -/
  rk_submod : ∀ A B : Finset α, rk (A ∪ B) + rk (A ∩ B) ≤ rk A + rk B

namespace FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The rank of the matroid `M`. -/
def rank (M : FinMatroid α) : ℕ := M.rk Finset.univ

/-- A finite matroid is simple iff it has no loops and no parallel elements (equivalently,
every subset of cardinality at most 2 has rank equal to its cardinality). -/
def IsSimple (M : FinMatroid α) : Prop :=
  ∀ A : Finset α, A.card ≤ 2 → M.rk A = A.card

/-- Standard Tutte 2-connectivity (matroid connectedness): `M` has no 1-separation. -/
def IsConnected (M : FinMatroid α) : Prop :=
  ∀ A : Finset α, 1 ≤ A.card → 1 ≤ Aᶜ.card → M.rank + 1 ≤ M.rk A + M.rk Aᶜ

/-- Standard Tutte 3-connectivity: `M` has no 1-separation and no 2-separation. -/
def IsThreeConnected (M : FinMatroid α) : Prop :=
  M.IsConnected ∧
    ∀ A : Finset α, 2 ≤ A.card → 2 ≤ Aᶜ.card → M.rank + 2 ≤ M.rk A + M.rk Aᶜ

/-- The diagonal second chain characteristic polynomial `χ_M^2(t, t)` (Lazzaro–Wakefield–Weiss,
`arXiv:2508.04789`, Definition 1.1):
`χ_M^2(t, t) = ∑_{A₁ ⊆ A₂ ⊆ E} (-1)^{|A₁| + |A₂|} t^{(rk(M) - rk(A₁)) + (rk(M) - rk(A₂))}`. -/
noncomputable def chi2DiagPoly (M : FinMatroid α) : ℤ[X] :=
  ∑ A₁ : Finset α, ∑ A₂ ∈ Finset.univ.filter (fun A₂ : Finset α => A₁ ⊆ A₂),
    Polynomial.C ((-1 : ℤ) ^ (A₁.card + A₂.card)) *
      Polynomial.X ^ ((M.rank - M.rk A₁) + (M.rank - M.rk A₂))

end FinMatroid

/-- **Calibration Check:** On `U_{2, 3}`, `χ_M^2(t, t) = 1 - 3t + 5t^2 - 3t^3 + t^4`. -/
theorem chi2DiagPoly_u23_calibration :
    ∀ (M : FinMatroid (Fin 3)),
      (∀ A : Finset (Fin 3), M.rk A = min 2 A.card) →
      M.chi2DiagPoly =
        1 - 3 * Polynomial.X + 5 * Polynomial.X ^ 2 - 3 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  sorry

/-- **Main Theorem 1 (Exact Lower Rank Threshold — Rank `≤ 3` Is Always Log-Concave):**
For every finite matroid `M` of rank `r ≤ 3`, `χ_M^2(t, t)` has strictly alternating nonzero
coefficients on degrees `0, ..., 2r`, vanishes above degree `2r`, and is logarithmically concave
everywhere. -/
theorem chi2DiagPoly_logConcave_of_rank_le_three :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank ≤ 3 →
      (∀ k ≤ 2 * M.rank, 0 < (-1 : ℤ) ^ k * M.chi2DiagPoly.coeff k) ∧
      (∀ k, 2 * M.rank < k → M.chi2DiagPoly.coeff k = 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        M.chi2DiagPoly.coeff (k - 1) * M.chi2DiagPoly.coeff (k + 1) ≤
          (M.chi2DiagPoly.coeff k) ^ 2) := by
  sorry

/-- **Strict Log-Concavity for Ranks `2` and `3`:** For every finite matroid `M` of rank
`2 ≤ r ≤ 3`, `χ_M^2(t, t)` is strictly logarithmically concave at every interior degree
`1 ≤ k < 2r`. -/
theorem chi2DiagPoly_strictly_logConcave_of_rank_two_three :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      2 ≤ M.rank → M.rank ≤ 3 →
      ∀ k : ℕ, 1 ≤ k → k < 2 * M.rank →
        M.chi2DiagPoly.coeff (k - 1) * M.chi2DiagPoly.coeff (k + 1) <
          (M.chi2DiagPoly.coeff k) ^ 2 := by
  sorry

/-- **Main Theorem 2a (Disproof of Conjecture 4.7 at Minimal Rank `4`):**
There exists a finite, simple, 3-connected matroid `M` of rank `4` whose `χ_M^2(t, t)` has
strictly alternating nonzero coefficients of degrees `0, ..., 8` violating log-concavity at
degree `2` (`(coeff 2)^2 < (coeff 1) * (coeff 3)`). -/
theorem exists_simple_threeConnected_rank4_chi2_not_logConcave :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (M : FinMatroid α),
      M.IsSimple ∧ M.IsThreeConnected ∧ M.rank = 4 ∧
      (∀ k ≤ 8, 0 < (-1 : ℤ) ^ k * M.chi2DiagPoly.coeff k) ∧
      (∀ k, 8 < k → M.chi2DiagPoly.coeff k = 0) ∧
      (M.chi2DiagPoly.coeff 2) ^ 2 <
        M.chi2DiagPoly.coeff 1 * M.chi2DiagPoly.coeff 3 := by
  sorry

/-- **Main Theorem 2b (Arbitrarily Small Log-Concavity Ratio at Rank `4`):**
For every `C, N : ℕ`, there exists a finite, simple, 3-connected matroid `M` of rank `4` on at
least `N` elements whose `χ_M^2(t, t)` has strictly alternating nonzero coefficients of degrees
`0, ..., 8` satisfying `C * (coeff 2)^2 < (coeff 1) * (coeff 3)`. -/
theorem rank4_chi2_logConcavity_ratio_arbitrarily_small :
    ∀ C N : ℕ, ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (M : FinMatroid α),
      N ≤ Fintype.card α ∧ M.IsSimple ∧ M.IsThreeConnected ∧ M.rank = 4 ∧
      (∀ k ≤ 8, 0 < (-1 : ℤ) ^ k * M.chi2DiagPoly.coeff k) ∧
      (∀ k, 8 < k → M.chi2DiagPoly.coeff k = 0) ∧
      (C : ℤ) * (M.chi2DiagPoly.coeff 2) ^ 2 <
        M.chi2DiagPoly.coeff 1 * M.chi2DiagPoly.coeff 3 := by
  sorry

/-- **Main Theorem 3 (Failure in Every Rank `r ≥ 4`):**
For every `r ≥ 4` and `C : ℕ`, there exists a finite simple matroid `M` of rank `r` whose
`χ_M^2(t, t)` has strictly alternating nonzero coefficients of degrees `0, ..., 2r` satisfying
`C * (coeff 2)^2 < (coeff 1) * (coeff 3)`. -/
theorem exists_simple_rank_ge_four_chi2_not_logConcave :
    ∀ r : ℕ, 4 ≤ r → ∀ C : ℕ,
      ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (M : FinMatroid α),
        M.IsSimple ∧ M.rank = r ∧
        (∀ k ≤ 2 * r, 0 < (-1 : ℤ) ^ k * M.chi2DiagPoly.coeff k) ∧
        (∀ k, 2 * r < k → M.chi2DiagPoly.coeff k = 0) ∧
        (C : ℤ) * (M.chi2DiagPoly.coeff 2) ^ 2 <
          M.chi2DiagPoly.coeff 1 * M.chi2DiagPoly.coeff 3 := by
  sorry

end LwwConj47
