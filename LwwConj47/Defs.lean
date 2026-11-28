module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# Core Definitions for `LwwConj47`

Verbatim copy of the definitions in `Challenge.lean`.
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

end LwwConj47
