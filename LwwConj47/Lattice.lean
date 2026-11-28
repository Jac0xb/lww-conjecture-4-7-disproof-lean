module

public import LwwConj47.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Lattice of Flats, Rota's Formula, and Flat-Lattice Expansion of `χ_M^2(t, t)`

Proves directly from `LwwConj47.Defs` (verbatim copy of `Challenge.lean`) for **arbitrary** finite
matroids `M : FinMatroid α` (no simplicity or looplessness assumption):
1. Closure operator `cl`, bottom flat `botFlat`, lattice intervals `interval`, rank slices `slice`,
   and Möbius function `mu`.
2. **Lemma 3.1 (`chi2DiagPoly_eq_flat_sum`):** Exact flat-lattice identity
   `M.chi2DiagPoly = ∑ F ∈ M.interval M.botFlat Finset.univ, X^(M.rank - M.rk F) * M.charPoly F univ`
   derived directly from Definition 1.1.
3. Closed-form Möbius formulas for relative ranks `0, 1, 2, 3, 4` and exact universal coefficient
   formulas for `χ_M^2(t, t)` in ranks `0, 1, 2, 3, 4` (including the `U_{2, 3}` calibration).
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace LwwConj47.FinMatroid

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### 1. Basic Lattice-of-Flats, `botFlat`, and Closure Operator `cl` -/

/-- A subset `F` is a flat (closed set) of `M` iff adding any element outside `F` strictly
increases its rank. -/
def IsFlat (M : FinMatroid α) (F : Finset α) : Prop :=
  ∀ x : α, x ∉ F → M.rk F < M.rk (insert x F)

/-- The finite set of all flats of `M`. -/
noncomputable def flats (M : FinMatroid α) : Finset (Finset α) := by
  classical
  exact Finset.univ.filter M.IsFlat

/-- The bottom flat of `M` (the set of loops; empty when `M` is simple). -/
noncomputable def botFlat (M : FinMatroid α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => M.rk {x} = 0)

/-- The closed interval `[F, G]` in the lattice of flats of `M`. -/
noncomputable def interval (M : FinMatroid α) (F G : Finset α) : Finset (Finset α) :=
  M.flats.filter (fun H => F ⊆ H ∧ H ⊆ G)

/-- The Möbius function `μ(F, G)` on the lattice of flats of `M`. -/
noncomputable def mu (M : FinMatroid α) (F G : Finset α) : ℤ :=
  if M.IsFlat F ∧ M.IsFlat G ∧ F ⊆ G then
    if F = G then 1
    else - ∑ H ∈ (M.interval F G).erase G,
      if M.rk H - M.rk F < M.rk G - M.rk F then mu M F H else 0
  else 0
termination_by M.rk G - M.rk F

/-- The characteristic polynomial `χ_{[F, G]}(t) = ∑_{H ∈ [F, G]} μ(F, H) t^{rk(G) - rk(H)}`. -/
noncomputable def charPoly (M : FinMatroid α) (F G : Finset α) : ℤ[X] :=
  ∑ H ∈ M.interval F G, Polynomial.C (M.mu F H) * Polynomial.X ^ (M.rk G - M.rk H)

lemma rk_empty (M : FinMatroid α) : M.rk ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using M.rk_le_card ∅)

lemma rk_insert_le_add_one (M : FinMatroid α) (A : Finset α) (x : α) :
    M.rk (insert x A) ≤ M.rk A + 1 := by
  have hsub := M.rk_submod {x} A
  have hcard : M.rk {x} ≤ 1 := by simpa using M.rk_le_card {x}
  have hunion : ({x} : Finset α) ∪ A = insert x A := Finset.singleton_union x A
  rw [hunion] at hsub
  omega

lemma rk_lt_of_ssubset (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hFG : F ⊂ G) : M.rk F < M.rk G := by
  obtain ⟨x, hxG, hxF⟩ := Finset.exists_of_ssubset hFG
  exact lt_of_lt_of_le (hF x hxF) (M.rk_mono (Finset.insert_subset hxG hFG.subset))

lemma eq_of_subset_of_rk_eq (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hFG : F ⊆ G) (hrk : M.rk F = M.rk G) : F = G := by
  by_contra hne
  have hlt := M.rk_lt_of_ssubset hF (Finset.ssubset_iff_subset_ne.mpr ⟨hFG, hne⟩)
  omega

lemma isFlat_univ (M : FinMatroid α) : M.IsFlat Finset.univ :=
  fun x hx => (hx (Finset.mem_univ x)).elim

lemma rk_eq_zero_of_subset_botFlat (M : FinMatroid α) :
    ∀ S : Finset α, S ⊆ M.botFlat → M.rk S = 0 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; exact M.rk_empty
  | @insert x S hx ih =>
    intro hsub
    have hx0 : M.rk {x} = 0 := by
      have hxmem : x ∈ M.botFlat := hsub (Finset.mem_insert_self x S)
      simpa [botFlat] using hxmem
    have hS0 : M.rk S = 0 := ih (Finset.Subset.trans (Finset.subset_insert x S) hsub)
    have hsubmod := M.rk_submod {x} S
    rw [Finset.singleton_union] at hsubmod
    omega

lemma rk_botFlat (M : FinMatroid α) : M.rk M.botFlat = 0 :=
  M.rk_eq_zero_of_subset_botFlat M.botFlat Finset.Subset.rfl

lemma isFlat_botFlat (M : FinMatroid α) : M.IsFlat M.botFlat := by
  classical
  intro x hx
  rw [M.rk_botFlat]
  have hxne : M.rk {x} ≠ 0 := by
    intro h0
    exact hx (by simp [botFlat, h0])
  have hle : M.rk {x} ≤ M.rk (insert x M.botFlat) :=
    M.rk_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x M.botFlat))
  omega

lemma botFlat_subset_of_isFlat (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    M.botFlat ⊆ F := by
  classical
  intro x hx
  by_contra hxF
  have hx0 : M.rk {x} = 0 := by simpa [botFlat] using hx
  have hsub := M.rk_submod {x} F
  rw [Finset.singleton_union] at hsub
  have hlt := hF x hxF
  omega

lemma botFlat_eq_empty_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) :
    M.botFlat = ∅ := by
  classical
  ext x
  simp only [botFlat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  have h1 : M.rk {x} = 1 := by simpa using hS {x} (by simp)
  omega

lemma isFlat_empty_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) :
    M.IsFlat ∅ := by
  rw [← M.botFlat_eq_empty_of_isSimple hS]
  exact M.isFlat_botFlat

lemma mem_flats_iff (M : FinMatroid α) {H : Finset α} :
    H ∈ M.flats ↔ M.IsFlat H := by
  classical
  simp [flats]

lemma mem_interval_iff (M : FinMatroid α) {F G H : Finset α} :
    H ∈ M.interval F G ↔ M.IsFlat H ∧ F ⊆ H ∧ H ⊆ G := by
  simp [interval, mem_flats_iff]

/-- Closure operator `cl(A) = {x : rk(insert x A) = rk(A)}`. -/
noncomputable def cl (M : FinMatroid α) (A : Finset α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => M.rk (insert x A) = M.rk A)

lemma mem_cl_iff (M : FinMatroid α) {A : Finset α} {x : α} :
    x ∈ M.cl A ↔ M.rk (insert x A) = M.rk A := by
  classical
  simp [cl]

lemma subset_cl (M : FinMatroid α) (A : Finset α) : A ⊆ M.cl A := by
  intro x hx
  rw [M.mem_cl_iff, Finset.insert_eq_of_mem hx]

private lemma rk_union_eq_of_subset_cl (M : FinMatroid α) (A : Finset α) :
    ∀ S : Finset α, S ⊆ M.cl A → M.rk (S ∪ A) = M.rk A := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert x S hx ih =>
    intro hsub
    have hxcl : M.rk (insert x A) = M.rk A :=
      (M.mem_cl_iff).mp (hsub (Finset.mem_insert_self x S))
    have hSA : M.rk (S ∪ A) = M.rk A :=
      ih (Finset.Subset.trans (Finset.subset_insert x S) hsub)
    have hge : M.rk A ≤ M.rk (insert x S ∪ A) := M.rk_mono Finset.subset_union_right
    have hsubmod := M.rk_submod (insert x A) (S ∪ A)
    have hunion : insert x A ∪ (S ∪ A) = insert x S ∪ A := by
      ext y; simp only [Finset.mem_union, Finset.mem_insert]
      exact ⟨fun h => by rcases h with (rfl | hA) | (hS | hA) <;> simp [*],
        fun h => by rcases h with (rfl | hS) | hA <;> simp [*]⟩
    have hinter : A ⊆ insert x A ∩ (S ∪ A) := by
      intro y hy; simp [hy]
    have hle_inter : M.rk A ≤ M.rk (insert x A ∩ (S ∪ A)) := M.rk_mono hinter
    rw [hunion, hxcl, hSA] at hsubmod
    omega

lemma rk_cl (M : FinMatroid α) (A : Finset α) : M.rk (M.cl A) = M.rk A := by
  have h := M.rk_union_eq_of_subset_cl A (M.cl A) Finset.Subset.rfl
  rwa [Finset.union_eq_left.mpr (M.subset_cl A)] at h

lemma isFlat_cl (M : FinMatroid α) (A : Finset α) : M.IsFlat (M.cl A) := by
  intro x hx
  rw [M.rk_cl]
  have hne : M.rk (insert x A) ≠ M.rk A := by
    intro heq
    exact hx ((M.mem_cl_iff).mpr heq)
  have h1 : M.rk A ≤ M.rk (insert x A) := M.rk_mono (Finset.subset_insert x A)
  have h2 : M.rk (insert x A) ≤ M.rk (insert x (M.cl A)) :=
    M.rk_mono (Finset.insert_subset_insert x (M.subset_cl A))
  omega

lemma cl_subset_of_isFlat (M : FinMatroid α) {A F : Finset α}
    (hF : M.IsFlat F) (hAF : A ⊆ F) : M.cl A ⊆ F := by
  intro x hx
  by_contra hxF
  have hxcl : M.rk (insert x A) = M.rk A := (M.mem_cl_iff).mp hx
  have hsub := M.rk_submod (insert x A) F
  have hunion : insert x A ∪ F = insert x F := by
    ext y
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ((rfl | hyA) | hyF)
      · exact Or.inl rfl
      · exact Or.inr (hAF hyA)
      · exact Or.inr hyF
    · rintro (rfl | hyF)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hyF
  have hinter : A ⊆ insert x A ∩ F := by
    intro y hy; exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hy, hAF hy⟩
  have hle_inter : M.rk A ≤ M.rk (insert x A ∩ F) := M.rk_mono hinter
  have hlt := hF x hxF
  rw [hunion, hxcl] at hsub
  omega

lemma isFlat_inter (M : FinMatroid α) {F₁ F₂ : Finset α}
    (h₁ : M.IsFlat F₁) (h₂ : M.IsFlat F₂) : M.IsFlat (F₁ ∩ F₂) := by
  intro x hx
  by_contra hle
  have hle' : M.rk (insert x (F₁ ∩ F₂)) ≤ M.rk (F₁ ∩ F₂) := Nat.le_of_not_lt hle
  have hge : M.rk (F₁ ∩ F₂) ≤ M.rk (insert x (F₁ ∩ F₂)) := M.rk_mono (Finset.subset_insert x _)
  have hcl : x ∈ M.cl (F₁ ∩ F₂) := (M.mem_cl_iff).mpr (Nat.le_antisymm hle' hge)
  have h1 : x ∈ F₁ := M.cl_subset_of_isFlat h₁ Finset.inter_subset_left hcl
  have h2 : x ∈ F₂ := M.cl_subset_of_isFlat h₂ Finset.inter_subset_right hcl
  exact hx (Finset.mem_inter.mpr ⟨h1, h2⟩)

lemma rk_cl_insert_eq_succ (M : FinMatroid α) {F : Finset α}
    (hF : M.IsFlat F) {x : α} (hx : x ∉ F) :
    M.rk (M.cl (insert x F)) = M.rk F + 1 := by
  rw [M.rk_cl]
  have hlt := hF x hx
  have hle := M.rk_insert_le_add_one F x
  omega

/-! ### 2. Unfolding Lemmas for `mu`, `charPoly`, and Rank Slices -/

lemma mu_self (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    M.mu F F = 1 := by
  rw [mu]
  simp [hF]

lemma mu_of_lt (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊂ G) :
    M.mu F G = - ∑ H ∈ (M.interval F G).erase G, M.mu F H := by
  rw [mu]
  have hne : F ≠ G := hFG.ne
  simp only [hF, hG, hFG.subset, and_self, ↓reduceIte, hne]
  congr 1
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [Finset.mem_erase, mem_interval_iff] at hH
  have hHG : H ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.2, hH.1⟩
  have h1 : M.rk F ≤ M.rk H := M.rk_mono hH.2.2.1
  have h2 : M.rk H < M.rk G := M.rk_lt_of_ssubset hH.2.1 hHG
  have hlt : M.rk H - M.rk F < M.rk G - M.rk F := by omega
  simp [hlt]

lemma charPoly_coeff (M : FinMatroid α) (F G : Finset α) (k : ℕ) :
    (M.charPoly F G).coeff k =
      ∑ H ∈ M.interval F G, if M.rk G - M.rk H = k then M.mu F H else 0 := by
  unfold charPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : M.rk G - M.rk H = k
  · simp [hk]
  · simp [hk, Ne.symm hk]

/-- Flats in `[F, G]` of relative rank `k` (`rk H = rk F + k`). -/
noncomputable def slice (M : FinMatroid α) (F G : Finset α) (k : ℕ) : Finset (Finset α) :=
  (M.interval F G).filter (fun H => M.rk H = M.rk F + k)

lemma mem_slice_iff (M : FinMatroid α) {F G H : Finset α} {k : ℕ} :
    H ∈ M.slice F G k ↔ M.IsFlat H ∧ F ⊆ H ∧ H ⊆ G ∧ M.rk H = M.rk F + k := by
  simp [slice, mem_interval_iff, and_assoc]

lemma slice_zero (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hFG : F ⊆ G) :
    M.slice F G 0 = {F} := by
  ext H
  simp only [mem_slice_iff, add_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hFH, _, hrk⟩
    exact (M.eq_of_subset_of_rk_eq hF hFH hrk.symm).symm
  · rintro rfl
    exact ⟨hF, Finset.Subset.rfl, hFG, rfl⟩

lemma slice_top (M : FinMatroid α) {F G : Finset α}
    (hG : M.IsFlat G) (hFG : F ⊆ G) :
    M.slice F G (M.rk G - M.rk F) = {G} := by
  ext H
  simp only [mem_slice_iff, Finset.mem_singleton]
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  constructor
  · rintro ⟨hH, _, hHG, hrk⟩
    exact M.eq_of_subset_of_rk_eq hH hHG (by omega)
  · rintro rfl
    exact ⟨hG, hFG, Finset.Subset.rfl, by omega⟩

lemma slice_top_of_eq (M : FinMatroid α) {F G : Finset α} {d : ℕ}
    (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = d) :
    M.slice F G d = {G} :=
  hd ▸ M.slice_top hG hFG

lemma exists_mem_slice (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) :
    ∀ k : ℕ, k ≤ M.rk G - M.rk F → (M.slice F G k).Nonempty
  | 0, _ => ⟨F, (M.mem_slice_iff).mpr ⟨hF, Finset.Subset.rfl, hFG, by omega⟩⟩
  | k + 1, hk => by
    have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
    obtain ⟨H, hH⟩ := M.exists_mem_slice hF hG hFG k (by omega)
    have hh := (M.mem_slice_iff).mp hH
    have hne : H ≠ G := by intro heq; subst heq; omega
    obtain ⟨x, hxG, hxH⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hh.2.2.1, hne⟩)
    refine ⟨M.cl (insert x H), (M.mem_slice_iff).mpr ⟨M.isFlat_cl _, ?_, ?_, ?_⟩⟩
    · exact hh.2.1.trans ((Finset.subset_insert x H).trans (M.subset_cl _))
    · exact M.cl_subset_of_isFlat hG (Finset.insert_subset hxG hh.2.2.1)
    · rw [M.rk_cl_insert_eq_succ hh.1 hxH, hh.2.2.2]; omega

lemma card_slice_one_ge_two (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : 2 ≤ M.rk G - M.rk F) :
    2 ≤ (M.slice F G 1).card := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  obtain ⟨P₁, hP₁⟩ := M.exists_mem_slice hF hG hFG 1 (by omega)
  have hp1 := (M.mem_slice_iff).mp hP₁
  have hne : P₁ ≠ G := by intro heq; subst heq; omega
  obtain ⟨y, hyG, hyP₁⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hp1.2.2.1, hne⟩)
  have hyF : y ∉ F := fun hy => hyP₁ (hp1.2.1 hy)
  let P₂ := M.cl (insert y F)
  have hP₂ : P₂ ∈ M.slice F G 1 := (M.mem_slice_iff).mpr
    ⟨M.isFlat_cl _, (Finset.subset_insert y F).trans (M.subset_cl _),
     M.cl_subset_of_isFlat hG (Finset.insert_subset hyG hFG), M.rk_cl_insert_eq_succ hF hyF⟩
  have hne12 : P₁ ≠ P₂ := by
    intro heq
    have hyP₂ : y ∈ P₂ := M.subset_cl _ (Finset.mem_insert_self y F)
    exact hyP₁ (heq ▸ hyP₂)
  have hsub : ({P₁, P₂} : Finset (Finset α)) ⊆ M.slice F G 1 := by
    intro P hP
    rcases Finset.mem_insert.mp hP with rfl | hP
    · exact hP₁
    · rwa [Finset.mem_singleton.mp hP]
  have hcard : ({P₁, P₂} : Finset (Finset α)).card = 2 := Finset.card_pair hne12
  exact hcard ▸ Finset.card_le_card hsub

lemma card_slice_one_ge_three (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : 3 ≤ M.rk G - M.rk F) :
    3 ≤ (M.slice F G 1).card := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  obtain ⟨H, hH⟩ := M.exists_mem_slice hF hG hFG 2 (by omega)
  have hh := (M.mem_slice_iff).mp hH
  have hcard2 := M.card_slice_one_ge_two hF hh.1 hh.2.1 (by omega)
  have hne : H ≠ G := by intro heq; subst heq; omega
  obtain ⟨z, hzG, hzH⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hh.2.2.1, hne⟩)
  have hzF : z ∉ F := fun hz => hzH (hh.2.1 hz)
  let P₃ := M.cl (insert z F)
  have hP₃ : P₃ ∈ M.slice F G 1 := (M.mem_slice_iff).mpr
    ⟨M.isFlat_cl _, (Finset.subset_insert z F).trans (M.subset_cl _),
     M.cl_subset_of_isFlat hG (Finset.insert_subset hzG hFG), M.rk_cl_insert_eq_succ hF hzF⟩
  have hP₃not : P₃ ∉ M.slice F H 1 := by
    intro hmem
    have hzP₃ : z ∈ P₃ := M.subset_cl _ (Finset.mem_insert_self z F)
    exact hzH (((M.mem_slice_iff).mp hmem).2.2.1 hzP₃)
  have hsub : insert P₃ (M.slice F H 1) ⊆ M.slice F G 1 := by
    intro P hP
    rcases Finset.mem_insert.mp hP with rfl | hP
    · exact hP₃
    · have hp := (M.mem_slice_iff).mp hP
      exact (M.mem_slice_iff).mpr ⟨hp.1, hp.2.1, hp.2.2.1.trans hh.2.2.1, hp.2.2.2⟩
  have hlt := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hP₃not] at hlt
  omega

lemma sum_interval_eq_sum_slices {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G : Finset α} {d : ℕ}
    (hFG : F ⊆ G) (hd : M.rk G - M.rk F = d) (g : Finset α → β) :
    ∑ H ∈ M.interval F G, g H =
      ∑ k ∈ Finset.range (d + 1), ∑ H ∈ M.slice F G k, g H := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  rw [← Finset.sum_fiberwise_of_maps_to (s := M.interval F G) (t := Finset.range (d + 1))
      (g := fun H => M.rk H - M.rk F)]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext H
    simp only [Finset.mem_filter, mem_slice_iff, mem_interval_iff, and_assoc]
    constructor
    · rintro ⟨hH, hFH, hHG, hk⟩
      have := M.rk_mono hFH
      exact ⟨hH, hFH, hHG, by omega⟩
    · rintro ⟨hH, hFH, hHG, hk⟩
      exact ⟨hH, hFH, hHG, by omega⟩
  · intro H hH
    rw [mem_interval_iff] at hH
    have h1 := M.rk_mono hH.2.1
    have h2 := M.rk_mono hH.2.2
    rw [Finset.mem_range]
    omega

lemma sum_interval_erase_top {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G : Finset α} {d : ℕ}
    (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = d) (g : Finset α → β) :
    ∑ H ∈ (M.interval F G).erase G, g H =
      ∑ k ∈ Finset.range d, ∑ H ∈ M.slice F G k, g H := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  rw [← Finset.sum_fiberwise_of_maps_to (s := (M.interval F G).erase G) (t := Finset.range d)
      (g := fun H => M.rk H - M.rk F)]
  · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr ?_ fun _ _ => rfl
    have hkd : k < d := Finset.mem_range.mp hk
    ext H
    simp only [Finset.mem_filter, Finset.mem_erase, mem_slice_iff, mem_interval_iff, and_assoc]
    constructor
    · rintro ⟨_, hH, hFH, hHG, hsub⟩
      have := M.rk_mono hFH
      exact ⟨hH, hFH, hHG, by omega⟩
    · rintro ⟨hH, hFH, hHG, hrk⟩
      have hne : H ≠ G := by intro heq; subst heq; omega
      exact ⟨hne, hH, hFH, hHG, by omega⟩
  · intro H hH
    rw [Finset.mem_erase, mem_interval_iff] at hH
    have h1 := M.rk_mono hH.2.2.1
    have h2 := M.rk_lt_of_ssubset hH.2.1 (Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.2, hH.1⟩)
    rw [Finset.mem_range]
    omega

lemma sum_slice_swap {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) (F G : Finset α) (a b : ℕ) (hab : a ≤ b)
    (g : Finset α → Finset α → β) :
    ∑ H₂ ∈ M.slice F G b, ∑ H₁ ∈ M.slice F H₂ a, g H₁ H₂ =
      ∑ H₁ ∈ M.slice F G a, ∑ H₂ ∈ M.slice H₁ G (b - a), g H₁ H₂ := by
  classical
  have hL : ∑ H₂ ∈ M.slice F G b, ∑ H₁ ∈ M.slice F H₂ a, g H₁ H₂ =
      ∑ H₂ ∈ M.slice F G b, ∑ H₁ ∈ M.slice F G a, if H₁ ⊆ H₂ then g H₁ H₂ else 0 := by
    refine Finset.sum_congr rfl fun H₂ hH₂ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    rw [mem_slice_iff] at hH₂
    ext H₁
    simp only [Finset.mem_filter, mem_slice_iff]
    exact ⟨fun ⟨h1, hF1, h12, hr1⟩ => ⟨⟨h1, hF1, h12.trans hH₂.2.2.1, hr1⟩, h12⟩,
      fun ⟨⟨h1, hF1, _, hr1⟩, h12⟩ => ⟨h1, hF1, h12, hr1⟩⟩
  have hR : ∑ H₁ ∈ M.slice F G a, ∑ H₂ ∈ M.slice H₁ G (b - a), g H₁ H₂ =
      ∑ H₁ ∈ M.slice F G a, ∑ H₂ ∈ M.slice F G b, if H₁ ⊆ H₂ then g H₁ H₂ else 0 := by
    refine Finset.sum_congr rfl fun H₁ hH₁ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    rw [mem_slice_iff] at hH₁
    ext H₂
    simp only [Finset.mem_filter, mem_slice_iff]
    constructor
    · rintro ⟨h2, h12, h2G, hr2⟩
      exact ⟨⟨h2, hH₁.2.1.trans h12, h2G, by omega⟩, h12⟩
    · rintro ⟨⟨h2, _, h2G, hr2⟩, h12⟩
      exact ⟨h2, h12, h2G, by omega⟩
  rw [hL, hR, Finset.sum_comm]

/-! ### 3. Flag `f`-Vector Chain Counts -/

noncomputable def c1 (M : FinMatroid α) (F G : Finset α) : ℤ := (M.slice F G 1).card
noncomputable def c2 (M : FinMatroid α) (F G : Finset α) : ℤ := (M.slice F G 2).card
noncomputable def c12 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₂ ∈ M.slice F G 2, M.c1 F H₂
noncomputable def c3 (M : FinMatroid α) (F G : Finset α) : ℤ := (M.slice F G 3).card
noncomputable def c13 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₃ ∈ M.slice F G 3, M.c1 F H₃
noncomputable def c23 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₃ ∈ M.slice F G 3, M.c2 F H₃
noncomputable def c123 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₃ ∈ M.slice F G 3, M.c12 F H₃

lemma sum_c1_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 1, M.c1 H G = M.c12 F G := by
  simp only [c12, c1, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 1 2 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c1_slice2 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 2, M.c1 H G = M.c23 F G := by
  simp only [c23, c2, c1, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 2 3 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c2_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 1, M.c2 H G = M.c13 F G := by
  simp only [c13, c1, c2, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 1 3 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c12_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₁ ∈ M.slice F G 1, M.c12 H₁ G = M.c123 F G := by
  calc
    ∑ H₁ ∈ M.slice F G 1, ∑ H₃ ∈ M.slice H₁ G 2, M.c1 H₁ H₃
      = ∑ H₃ ∈ M.slice F G 3, ∑ H₁ ∈ M.slice F H₃ 1, M.c1 H₁ H₃ :=
        (M.sum_slice_swap F G 1 3 (by omega) (fun H₁ H₃ => M.c1 H₁ H₃)).symm
    _ = ∑ H₃ ∈ M.slice F G 3, M.c12 F H₃ :=
        Finset.sum_congr rfl fun H₃ _ => M.sum_c1_slice1 F H₃

/-! ### 4. Lemma 3.1: Flat-Lattice Formula for `χ_M^2(t, t)` Directly from Definition 1.1 -/

omit [Fintype α] in
private lemma sum_powerset_neg_one_pow {S : Finset α} :
    ∑ B ∈ S.powerset, (-1 : ℤ) ^ B.card = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp
  · simp only [hS, ↓reduceIte]
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    let S₀ := S.powerset.filter (fun B => e ∉ B)
    let S₁ := S.powerset.filter (fun B => e ∈ B)
    have hsplit : ∑ B ∈ S.powerset, (-1 : ℤ) ^ B.card =
        (∑ B ∈ S₀, (-1 : ℤ) ^ B.card) + (∑ B ∈ S₁, (-1 : ℤ) ^ B.card) := by
      rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun B => e ∉ B)]
      congr 2
      ext B; simp [S₁]
    have hbij : ∑ B ∈ S₁, (-1 : ℤ) ^ B.card = - ∑ B ∈ S₀, (-1 : ℤ) ^ B.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun B _ => B.erase e) ?_ ?_ ?_ ?_
      · intro B hB
        simp only [S₁, S₀, Finset.mem_filter, Finset.mem_powerset] at hB ⊢
        exact ⟨(Finset.erase_subset e B).trans hB.1, Finset.notMem_erase e B⟩
      · intro B₁ hB₁ B₂ hB₂ h
        simp only [S₁, Finset.mem_filter] at hB₁ hB₂
        have := congrArg (insert e) h
        rwa [Finset.insert_erase hB₁.2, Finset.insert_erase hB₂.2] at this
      · intro B hB
        simp only [S₀, S₁, Finset.mem_filter, Finset.mem_powerset] at hB ⊢
        exact ⟨insert e B, ⟨Finset.insert_subset he hB.1, Finset.mem_insert_self e B⟩,
          Finset.erase_insert hB.2⟩
      · intro B hB
        simp only [S₁, Finset.mem_filter] at hB
        have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨e, hB.2⟩
        have hce : B.card = (B.erase e).card + 1 := by
          rw [Finset.card_erase_of_mem hB.2]; omega
        rw [hce, pow_succ]; ring
    rw [hsplit, hbij, add_neg_cancel]

private lemma chi2DiagPoly_eq_sum_powerset (M : FinMatroid α) :
    M.chi2DiagPoly =
      ∑ A₁ : Finset α,
        Polynomial.X ^ (M.rank - M.rk A₁) *
          (∑ B ∈ A₁ᶜ.powerset,
            Polynomial.C ((-1 : ℤ) ^ B.card) * Polynomial.X ^ (M.rank - M.rk (A₁ ∪ B))) := by
  unfold chi2DiagPoly
  refine Finset.sum_congr rfl fun A₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun A₂ _ => A₂ \ A₁) ?_ ?_ ?_ ?_
  · intro A₂ hA₂
    rw [Finset.mem_powerset]
    intro x hx
    rw [Finset.mem_sdiff] at hx
    exact Finset.mem_compl.mpr hx.2
  · intro A₂ hA₂ A₂' hA₂' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA₂ hA₂'
    have := congrArg (A₁ ∪ ·) h
    rwa [Finset.union_sdiff_of_subset hA₂, Finset.union_sdiff_of_subset hA₂'] at this
  · intro B hB
    rw [Finset.mem_powerset] at hB
    have hdisj : Disjoint A₁ B := Finset.disjoint_right.mpr fun x hx =>
      Finset.mem_compl.mp (hB hx)
    refine ⟨A₁ ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
    exact Finset.union_sdiff_cancel_left hdisj
  · intro A₂ hA₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA₂
    have hunion : A₁ ∪ (A₂ \ A₁) = A₂ := Finset.union_sdiff_of_subset hA₂
    have hcard : A₁.card + A₂.card = 2 * A₁.card + (A₂ \ A₁).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hA₂
      omega
    have hsign : (-1 : ℤ) ^ (A₁.card + A₂.card) = (-1 : ℤ) ^ (A₂ \ A₁).card := by
      rw [hcard, pow_add, pow_mul]
      norm_num
    rw [hunion, hsign, pow_add]
    ring

private lemma sum_powerset_eq_zero_of_not_isFlat (M : FinMatroid α) {A₁ : Finset α}
    (hnf : ¬ M.IsFlat A₁) :
    ∑ B ∈ A₁ᶜ.powerset,
      Polynomial.C ((-1 : ℤ) ^ B.card) * Polynomial.X ^ (M.rank - M.rk (A₁ ∪ B)) = 0 := by
  unfold IsFlat at hnf
  push Not at hnf
  obtain ⟨e, heA, hle⟩ := hnf
  have hge : M.rk A₁ ≤ M.rk (insert e A₁) := M.rk_mono (Finset.subset_insert e A₁)
  have hecl : e ∈ M.cl A₁ := (M.mem_cl_iff).mpr (Nat.le_antisymm hle hge)
  have hrk_ins : ∀ B : Finset α, M.rk (A₁ ∪ insert e B) = M.rk (A₁ ∪ B) := by
    intro B
    have heclB : e ∈ M.cl (A₁ ∪ B) :=
      M.cl_subset_of_isFlat (M.isFlat_cl (A₁ ∪ B))
        (Finset.subset_union_left.trans (M.subset_cl _)) hecl
    have h1 := (M.mem_cl_iff).mp heclB
    rwa [← Finset.union_insert] at h1
  let f : Finset α → ℤ[X] := fun B =>
    Polynomial.C ((-1 : ℤ) ^ B.card) * Polynomial.X ^ (M.rank - M.rk (A₁ ∪ B))
  let S₀ := A₁ᶜ.powerset.filter (fun B => e ∉ B)
  let S₁ := A₁ᶜ.powerset.filter (fun B => e ∈ B)
  have hsplit : ∑ B ∈ A₁ᶜ.powerset, f B = (∑ B ∈ S₀, f B) + (∑ B ∈ S₁, f B) := by
    rw [← Finset.sum_filter_add_sum_filter_not A₁ᶜ.powerset (fun B => e ∉ B)]
    congr 2
    ext B; simp [S₁]
  have hbij : ∑ B ∈ S₁, f B = - ∑ B ∈ S₀, f B := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun B _ => B.erase e) ?_ ?_ ?_ ?_
    · intro B hB
      simp only [S₁, S₀, Finset.mem_filter, Finset.mem_powerset] at hB ⊢
      exact ⟨(Finset.erase_subset e B).trans hB.1, Finset.notMem_erase e B⟩
    · intro B₁ hB₁ B₂ hB₂ h
      simp only [S₁, Finset.mem_filter] at hB₁ hB₂
      have := congrArg (insert e) h
      rwa [Finset.insert_erase hB₁.2, Finset.insert_erase hB₂.2] at this
    · intro B hB
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_powerset] at hB ⊢
      exact ⟨insert e B,
        ⟨Finset.insert_subset (Finset.mem_compl.mpr heA) hB.1, Finset.mem_insert_self e B⟩,
        Finset.erase_insert hB.2⟩
    · intro B hB
      simp only [S₁, Finset.mem_filter] at hB
      have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨e, hB.2⟩
      have hce : B.card = (B.erase e).card + 1 := by
        rw [Finset.card_erase_of_mem hB.2]; omega
      have hrk : M.rk (A₁ ∪ B) = M.rk (A₁ ∪ B.erase e) := by
        conv_lhs => rw [← Finset.insert_erase hB.2]
        exact hrk_ins (B.erase e)
      dsimp only [f]
      rw [hrk, hce, pow_succ]
      simp
  change ∑ B ∈ A₁ᶜ.powerset, f B = 0
  rw [hsplit, hbij, add_neg_cancel]

private noncomputable def spanSum (M : FinMatroid α) (F H : Finset α) : ℤ :=
  ∑ B ∈ A₁_filter, (-1 : ℤ) ^ B.card
where
  A₁_filter := Fᶜ.powerset.filter (fun B => M.cl (F ∪ B) = H)

private lemma sum_spanSum_eq (M : FinMatroid α) {F G : Finset α}
    (_hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) :
    ∑ H ∈ M.interval F G, M.spanSum F H = if F = G then 1 else 0 := by
  have h1 : ∑ H ∈ M.interval F G, M.spanSum F H = ∑ B ∈ (G \ F).powerset, (-1 : ℤ) ^ B.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (G \ F).powerset) (t := M.interval F G)
        (g := fun B => M.cl (F ∪ B))]
    · refine Finset.sum_congr rfl fun H hH => ?_
      rw [mem_interval_iff] at hH
      unfold spanSum spanSum.A₁_filter
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hB, hcl⟩
        refine ⟨?_, hcl⟩
        intro x hx
        have hxF : x ∉ F := Finset.mem_compl.mp (hB hx)
        have hxH : x ∈ H := hcl ▸ M.subset_cl (F ∪ B) (Finset.mem_union_right F hx)
        exact Finset.mem_sdiff.mpr ⟨hH.2.2 hxH, hxF⟩
      · rintro ⟨hB, hcl⟩
        refine ⟨?_, hcl⟩
        intro x hx
        exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hB hx)).2
    · intro B hB
      rw [Finset.mem_powerset] at hB
      rw [mem_interval_iff]
      refine ⟨M.isFlat_cl _, Finset.subset_union_left.trans (M.subset_cl _),
        M.cl_subset_of_isFlat hG ?_⟩
      exact Finset.union_subset hFG (hB.trans Finset.sdiff_subset)
  rw [h1, sum_powerset_neg_one_pow]
  have hiff : G \ F = ∅ ↔ F = G := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Finset.Subset.antisymm hFG h, fun h => h ▸ Finset.Subset.rfl⟩
  by_cases heq : F = G
  · simp [heq]
  · simp [heq, show G \ F ≠ ∅ from fun h => heq (hiff.mp h)]

private lemma spanSum_eq_mu_aux (M : FinMatroid α) :
    ∀ (d : ℕ) {F G : Finset α}, M.IsFlat F → M.IsFlat G → F ⊆ G → M.rk G - M.rk F = d →
      M.spanSum F G = M.mu F G
  | 0, F, G, hF, hG, hFG, hd => by
    have hfeq : F = G := M.eq_of_subset_of_rk_eq hF hFG (by have := M.rk_mono hFG; omega)
    subst hfeq
    have h := M.sum_spanSum_eq hF hF Finset.Subset.rfl
    have hint : M.interval F F = {F} := by
      ext H; simp only [mem_interval_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, h1, h2⟩ => Finset.Subset.antisymm h2 h1,
        fun h => by subst h; exact ⟨hF, Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
    rw [hint, Finset.sum_singleton] at h
    simp only [↓reduceIte] at h
    rw [h, M.mu_self hF]
  | d + 1, F, G, hF, hG, hFG, hd => by
    have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
    have hsum := M.sum_spanSum_eq hF hG hFG
    simp only [hlt.ne, ↓reduceIte] at hsum
    have hmem : G ∈ M.interval F G := (M.mem_interval_iff).mpr ⟨hG, hFG, Finset.Subset.rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem] at hsum
    have hih : ∑ H ∈ (M.interval F G).erase G, M.spanSum F H =
        ∑ H ∈ (M.interval F G).erase G, M.mu F H := by
      refine Finset.sum_congr rfl fun H hH => ?_
      rw [Finset.mem_erase, mem_interval_iff] at hH
      have hHG : H ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.2, hH.1⟩
      have h1 : M.rk F ≤ M.rk H := M.rk_mono hH.2.2.1
      have h2 : M.rk H < M.rk G := M.rk_lt_of_ssubset hH.2.1 hHG
      exact M.spanSum_eq_mu_aux (M.rk H - M.rk F) hF hH.2.1 hH.2.2.1 rfl
    rw [hih] at hsum
    rw [M.mu_of_lt hF hG hlt]
    linarith
termination_by d _ _ _ _ _ _ => d
decreasing_by omega

private lemma sum_powerset_eq_charPoly_of_isFlat (M : FinMatroid α) {F : Finset α}
    (hF : M.IsFlat F) :
    ∑ B ∈ Fᶜ.powerset,
      Polynomial.C ((-1 : ℤ) ^ B.card) * Polynomial.X ^ (M.rank - M.rk (F ∪ B)) =
    M.charPoly F Finset.univ := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Fᶜ.powerset) (t := M.interval F Finset.univ)
      (g := fun B => M.cl (F ∪ B))]
  · unfold charPoly
    refine Finset.sum_congr rfl fun H hH => ?_
    rw [mem_interval_iff] at hH
    have hconst :
        ∑ B ∈ Fᶜ.powerset.filter (fun B => M.cl (F ∪ B) = H),
          Polynomial.C ((-1 : ℤ) ^ B.card) * Polynomial.X ^ (M.rank - M.rk (F ∪ B)) =
        (∑ B ∈ Fᶜ.powerset.filter (fun B => M.cl (F ∪ B) = H),
          Polynomial.C ((-1 : ℤ) ^ B.card)) * Polynomial.X ^ (M.rank - M.rk H) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun B hB => ?_
      have hcl := (Finset.mem_filter.mp hB).2
      have hrk : M.rk (F ∪ B) = M.rk H := by rw [← M.rk_cl (F ∪ B), hcl]
      rw [hrk]
    rw [hconst, ← map_sum]
    change Polynomial.C (M.spanSum F H) * Polynomial.X ^ (M.rank - M.rk H) =
      Polynomial.C (M.mu F H) * Polynomial.X ^ (M.rk Finset.univ - M.rk H)
    rw [M.spanSum_eq_mu_aux (M.rk H - M.rk F) hF hH.1 hH.2.1 rfl]
    rfl
  · intro B _
    rw [mem_interval_iff]
    exact ⟨M.isFlat_cl _, Finset.subset_union_left.trans (M.subset_cl _), Finset.subset_univ _⟩

/-- **Lemma 3.1 (Flat-Lattice Formula for `χ_M^2(t, t)`):**
For every finite matroid `M` (arbitrary, including with loops and parallel elements),
`χ_M^2(t, t) = ∑_{F ∈ L(M)} t^{rk(M) - rk(F)} χ_{M/F}(t)`. -/
theorem chi2DiagPoly_eq_flat_sum (M : FinMatroid α) :
    M.chi2DiagPoly =
      ∑ F ∈ M.interval M.botFlat Finset.univ,
        Polynomial.X ^ (M.rank - M.rk F) * M.charPoly F Finset.univ := by
  rw [M.chi2DiagPoly_eq_sum_powerset]
  rw [← Finset.sum_subset (Finset.subset_univ (M.interval M.botFlat Finset.univ))]
  · refine Finset.sum_congr rfl fun F hF => ?_
    rw [mem_interval_iff] at hF
    rw [M.sum_powerset_eq_charPoly_of_isFlat hF.1]
  · intro A₁ _ hnot
    have hnf : ¬ M.IsFlat A₁ := by
      intro hflat
      exact hnot ((M.mem_interval_iff).mpr ⟨hflat, M.botFlat_subset_of_isFlat hflat, Finset.subset_univ _⟩)
    rw [M.sum_powerset_eq_zero_of_not_isFlat hnf, mul_zero]

lemma chi2DiagPoly_coeff_eq_double_sum (M : FinMatroid α) (k : ℕ) :
    M.chi2DiagPoly.coeff k =
      ∑ F ∈ M.interval M.botFlat Finset.univ, ∑ G ∈ M.interval F Finset.univ,
        if (M.rank - M.rk F) + (M.rank - M.rk G) = k then M.mu F G else 0 := by
  rw [M.chi2DiagPoly_eq_flat_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun F _ => ?_
  unfold charPoly
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun G _ => ?_
  have h1 : Polynomial.X ^ (M.rank - M.rk F) *
      (Polynomial.C (M.mu F G) * Polynomial.X ^ (M.rk Finset.univ - M.rk G)) =
      Polynomial.C (M.mu F G) * Polynomial.X ^ ((M.rank - M.rk F) + (M.rank - M.rk G)) := by
    change Polynomial.X ^ (M.rank - M.rk F) *
      (Polynomial.C (M.mu F G) * Polynomial.X ^ (M.rank - M.rk G)) = _
    rw [pow_add]; ring
  rw [h1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : (M.rank - M.rk F) + (M.rank - M.rk G) = k
  · simp [hk]
  · simp [hk, Ne.symm hk]

lemma chi2DiagPoly_coeff_eq_zero_of_gt (M : FinMatroid α) {k : ℕ} (hk : 2 * M.rank < k) :
    M.chi2DiagPoly.coeff k = 0 := by
  rw [M.chi2DiagPoly_coeff_eq_double_sum]
  refine Finset.sum_eq_zero fun F _ => Finset.sum_eq_zero fun G _ => ?_
  simp only [show ¬((M.rank - M.rk F) + (M.rank - M.rk G) = k) by omega, ↓reduceIte]

lemma chi2DiagPoly_coeff_eq_slice_sum (M : FinMatroid α) (k : ℕ) :
    M.chi2DiagPoly.coeff k =
      ∑ a ∈ Finset.range (M.rank + 1),
        ∑ F ∈ M.slice M.botFlat Finset.univ a,
          ∑ b ∈ Finset.range (M.rank - a + 1),
            if (M.rank - a) + (M.rank - (a + b)) = k then
              ∑ G ∈ M.slice F Finset.univ b, M.mu F G
            else 0 := by
  rw [M.chi2DiagPoly_coeff_eq_double_sum]
  have hr : M.rk Finset.univ - M.rk M.botFlat = M.rank := by
    change M.rank - M.rk M.botFlat = M.rank; rw [M.rk_botFlat]; omega
  rw [M.sum_interval_eq_sum_slices (Finset.subset_univ M.botFlat) hr]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_le : a ≤ M.rank := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  refine Finset.sum_congr rfl fun F hF => ?_
  have hf := (M.mem_slice_iff).mp hF
  have hrkF : M.rk F = a := by rw [hf.2.2.2, M.rk_botFlat, zero_add]
  have hrF : M.rk Finset.univ - M.rk F = M.rank - a := by change M.rank - M.rk F = _; omega
  rw [M.sum_interval_eq_sum_slices (Finset.subset_univ F) hrF]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hcond
  · refine Finset.sum_congr rfl fun G hG => ?_
    have hg := (M.mem_slice_iff).mp hG
    have hrkG : M.rk G = a + b := by omega
    rw [hrkF, hrkG]; simp [hcond]
  · refine Finset.sum_eq_zero fun G hG => ?_
    have hg := (M.mem_slice_iff).mp hG
    have hrkG : M.rk G = a + b := by omega
    rw [hrkF, hrkG]; simp [hcond]

/-! ### 5. Exact Möbius Formulas for Relative Ranks `1, 2, 3, 4` -/

lemma mu_rk1 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 1) :
    M.mu F G = -1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd,
    Finset.sum_range_one, M.slice_zero hF hFG, Finset.sum_singleton, M.mu_self hF]

lemma mu_rk2 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 2) :
    M.mu F G = M.c1 F G - 1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd,
    Finset.sum_range_succ, Finset.sum_range_one, M.slice_zero hF hFG, Finset.sum_singleton,
    M.mu_self hF]
  have hs1 : ∑ H ∈ M.slice F G 1, M.mu F H = - M.c1 F G := by
    have hcongr : ∀ H ∈ M.slice F G 1, M.mu F H = -1 := fun H hH => by
      have hh := (M.mem_slice_iff).mp hH
      exact M.mu_rk1 hF hh.1 hh.2.1 (by omega)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, c1]
    ring
  rw [hs1]; ring

lemma mu_rk3 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 3) :
    M.mu F G = -(M.c12 F G - M.c2 F G - M.c1 F G + 1) := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    M.slice_zero hF hFG, Finset.sum_singleton, M.mu_self hF]
  have hs1 : ∑ H ∈ M.slice F G 1, M.mu F H = - M.c1 F G := by
    have hcongr : ∀ H ∈ M.slice F G 1, M.mu F H = -1 := fun H hH => by
      have hh := (M.mem_slice_iff).mp hH
      exact M.mu_rk1 hF hh.1 hh.2.1 (by omega)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, c1]; ring
  have hs2 : ∑ H ∈ M.slice F G 2, M.mu F H = M.c12 F G - M.c2 F G := by
    have hcongr : ∀ H ∈ M.slice F G 2, M.mu F H = M.c1 F H - 1 := fun H hH => by
      have hh := (M.mem_slice_iff).mp hH
      exact M.mu_rk2 hF hh.1 hh.2.1 (by omega)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, c12, c2]
  rw [hs1, hs2]; ring

lemma mu_rk4 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 4) :
    M.mu F G =
      M.c123 F G - M.c23 F G - M.c13 F G + M.c3 F G - M.c12 F G + M.c2 F G + M.c1 F G - 1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    M.slice_zero hF hFG, Finset.sum_singleton, M.mu_self hF]
  have hs1 : ∑ H ∈ M.slice F G 1, M.mu F H = - M.c1 F G := by
    have hcongr : ∀ H ∈ M.slice F G 1, M.mu F H = -1 := fun H hH => by
      have hh := (M.mem_slice_iff).mp hH
      exact M.mu_rk1 hF hh.1 hh.2.1 (by omega)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, c1]; ring
  have hs2 : ∑ H ∈ M.slice F G 2, M.mu F H = M.c12 F G - M.c2 F G := by
    have hcongr : ∀ H ∈ M.slice F G 2, M.mu F H = M.c1 F H - 1 := fun H hH => by
      have hh := (M.mem_slice_iff).mp hH
      exact M.mu_rk2 hF hh.1 hh.2.1 (by omega)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, c12, c2]
  have hs3 : ∑ H ∈ M.slice F G 3, M.mu F H = -(M.c123 F G - M.c23 F G - M.c13 F G + M.c3 F G) := by
    have hcongr : ∀ H ∈ M.slice F G 3, M.mu F H = -(M.c12 F H - M.c2 F H - M.c1 F H + 1) :=
      fun H hH => by
        have hh := (M.mem_slice_iff).mp hH
        exact M.mu_rk3 hF hh.1 hh.2.1 (by omega)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_neg_distrib]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    rfl
  rw [hs1, hs2, hs3]; ring

/-! ### 6. Universal Coefficient Formulas for `χ_M^2(t, t)` in Ranks `0, 1, 2, 3, 4` -/

private lemma sum_slice_mu_zero (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    ∑ G ∈ M.slice F Finset.univ 0, M.mu F G = 1 := by
  rw [M.slice_zero hF (Finset.subset_univ F), Finset.sum_singleton, M.mu_self hF]

private lemma sum_slice_mu_one (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    ∑ G ∈ M.slice F Finset.univ 1, M.mu F G = - M.c1 F Finset.univ := by
  have hcongr : ∀ G ∈ M.slice F Finset.univ 1, M.mu F G = -1 := fun G hG => by
    have hg := (M.mem_slice_iff).mp hG
    exact M.mu_rk1 hF hg.1 hg.2.1 (by omega)
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, c1]; ring

private lemma sum_slice_mu_two (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    ∑ G ∈ M.slice F Finset.univ 2, M.mu F G = M.c12 F Finset.univ - M.c2 F Finset.univ := by
  have hcongr : ∀ G ∈ M.slice F Finset.univ 2, M.mu F G = M.c1 F G - 1 := fun G hG => by
    have hg := (M.mem_slice_iff).mp hG
    exact M.mu_rk2 hF hg.1 hg.2.1 (by omega)
  rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, c12, c2]

private lemma sum_slice_mu_three (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    ∑ G ∈ M.slice F Finset.univ 3, M.mu F G =
      -(M.c123 F Finset.univ - M.c23 F Finset.univ - M.c13 F Finset.univ + M.c3 F Finset.univ) := by
  have hcongr : ∀ G ∈ M.slice F Finset.univ 3,
      M.mu F G = -(M.c12 F G - M.c2 F G - M.c1 F G + 1) := fun G hG => by
    have hg := (M.mem_slice_iff).mp hG
    exact M.mu_rk3 hF hg.1 hg.2.1 (by omega)
  rw [Finset.sum_congr rfl hcongr, Finset.sum_neg_distrib]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  rfl

lemma chi2DiagPoly_rk0 (M : FinMatroid α) (hr : M.rank = 0) :
    M.chi2DiagPoly = 1 := by
  ext k
  rw [M.chi2DiagPoly_coeff_eq_slice_sum, hr]
  simp only [Finset.sum_range_one, Nat.sub_zero, zero_add,
    M.slice_zero M.isFlat_botFlat (Finset.subset_univ _), Finset.sum_singleton,
    M.mu_self M.isFlat_botFlat, Polynomial.coeff_one]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, Ne.symm hk]

lemma chi2DiagPoly_rk1 (M : FinMatroid α) (hr : M.rank = 1) :
    M.chi2DiagPoly = 1 - Polynomial.X + Polynomial.X ^ 2 := by
  ext k
  rw [M.chi2DiagPoly_coeff_eq_slice_sum, hr]
  have htop : M.slice M.botFlat Finset.univ 1 = {Finset.univ} :=
    M.slice_top_of_eq M.isFlat_univ (Finset.subset_univ _) (by
      change M.rank - M.rk M.botFlat = 1; rw [hr, M.rk_botFlat])
  have hmu01 : M.mu M.botFlat Finset.univ = -1 :=
    M.mu_rk1 M.isFlat_botFlat M.isFlat_univ (Finset.subset_univ _) (by
      change M.rank - M.rk M.botFlat = 1; rw [hr, M.rk_botFlat])
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    M.slice_zero M.isFlat_botFlat (Finset.subset_univ _), htop, Finset.sum_singleton,
    M.mu_self M.isFlat_botFlat, hmu01, M.sum_slice_mu_zero M.isFlat_univ]
  rcases k with _ | _ | _ | k <;> simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]

lemma chi2DiagPoly_rk2 (M : FinMatroid α) (hr : M.rank = 2) :
    let n := M.c1 M.botFlat Finset.univ
    M.chi2DiagPoly =
      1 - Polynomial.C n * Polynomial.X + Polynomial.C (2 * n - 1) * Polynomial.X ^ 2 -
        Polynomial.C n * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  dsimp only
  have htop : M.slice M.botFlat Finset.univ 2 = {Finset.univ} :=
    M.slice_top_of_eq M.isFlat_univ (Finset.subset_univ _) (by
      change M.rank - M.rk M.botFlat = 2; rw [hr, M.rk_botFlat])
  have hc2_bot : M.c2 M.botFlat Finset.univ = 1 := by rw [c2, htop]; simp
  have hc12_bot : M.c12 M.botFlat Finset.univ = M.c1 M.botFlat Finset.univ := by
    rw [c12, htop, Finset.sum_singleton]
  have hslice1_mu1 : ∑ F ∈ M.slice M.botFlat Finset.univ 1, M.c1 F Finset.univ =
      M.c1 M.botFlat Finset.univ := by
    rw [M.sum_c1_slice1, hc12_bot]
  ext k
  rw [M.chi2DiagPoly_coeff_eq_slice_sum, hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self]
  have h00 : ∑ F ∈ M.slice M.botFlat Finset.univ 0, (if 2 + 2 = k then ∑ G ∈ M.slice F Finset.univ 0, M.mu F G else 0) =
      if 4 = k then 1 else 0 := by
    rw [M.slice_zero M.isFlat_botFlat (Finset.subset_univ _), Finset.sum_singleton,
      M.sum_slice_mu_zero M.isFlat_botFlat]
  have h01 : ∑ F ∈ M.slice M.botFlat Finset.univ 0, (if 2 + 1 = k then ∑ G ∈ M.slice F Finset.univ 1, M.mu F G else 0) =
      if 3 = k then - M.c1 M.botFlat Finset.univ else 0 := by
    rw [M.slice_zero M.isFlat_botFlat (Finset.subset_univ _), Finset.sum_singleton,
      M.sum_slice_mu_one M.isFlat_botFlat]
  have h02 : ∑ F ∈ M.slice M.botFlat Finset.univ 0, (if 2 + 0 = k then ∑ G ∈ M.slice F Finset.univ 2, M.mu F G else 0) =
      if 2 = k then M.c1 M.botFlat Finset.univ - 1 else 0 := by
    rw [M.slice_zero M.isFlat_botFlat (Finset.subset_univ _), Finset.sum_singleton,
      M.sum_slice_mu_two M.isFlat_botFlat, hc12_bot, hc2_bot]
  have h10 : ∑ F ∈ M.slice M.botFlat Finset.univ 1,
      ((if 1 + 1 = k then ∑ G ∈ M.slice F Finset.univ 0, M.mu F G else 0) +
       (if 1 + 0 = k then ∑ G ∈ M.slice F Finset.univ 1, M.mu F G else 0)) =
      (if 2 = k then M.c1 M.botFlat Finset.univ else 0) +
      (if 1 = k then - M.c1 M.botFlat Finset.univ else 0) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · split_ifs
      · have hc : ∀ F ∈ M.slice M.botFlat Finset.univ 1, ∑ G ∈ M.slice F Finset.univ 0, M.mu F G = 1 :=
          fun F hF => M.sum_slice_mu_zero ((M.mem_slice_iff).mp hF).1
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      · simp
    · split_ifs
      · have hc : ∀ F ∈ M.slice M.botFlat Finset.univ 1,
            ∑ G ∈ M.slice F Finset.univ 1, M.mu F G = - M.c1 F Finset.univ :=
          fun F hF => M.sum_slice_mu_one ((M.mem_slice_iff).mp hF).1
        rw [Finset.sum_congr rfl hc, Finset.sum_neg_distrib, hslice1_mu1]
      · simp
  have h20 : ∑ F ∈ M.slice M.botFlat Finset.univ 2,
      (if 0 + 0 = k then ∑ G ∈ M.slice F Finset.univ 0, M.mu F G else 0) =
      if 0 = k then 1 else 0 := by
    rw [htop, Finset.sum_singleton, M.sum_slice_mu_zero M.isFlat_univ]
  have h0all :
      ∑ F ∈ M.slice M.botFlat Finset.univ 0,
        (((if 2 + 2 = k then ∑ G ∈ M.slice F Finset.univ 0, M.mu F G else 0) +
          (if 2 + 1 = k then ∑ G ∈ M.slice F Finset.univ 1, M.mu F G else 0)) +
         (if 2 + 0 = k then ∑ G ∈ M.slice F Finset.univ 2, M.mu F G else 0)) =
      (if 4 = k then 1 else 0) + (if 3 = k then - M.c1 M.botFlat Finset.univ else 0) +
        (if 2 = k then M.c1 M.botFlat Finset.univ - 1 else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h00, h01, h02]
  rw [h0all, h10, h20]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rcases k with _ | _ | _ | _ | _ | k <;> (simp; try ring)

lemma chi2DiagPoly_rk3_coeffs (M : FinMatroid α) (hr : M.rank = 3) :
    let n := M.c1 M.botFlat Finset.univ
    let L := M.c2 M.botFlat Finset.univ
    let f12 := M.c12 M.botFlat Finset.univ
    M.chi2DiagPoly.coeff 0 = 1 ∧
    M.chi2DiagPoly.coeff 1 = -L ∧
    M.chi2DiagPoly.coeff 2 = f12 + L - n ∧
    M.chi2DiagPoly.coeff 3 = -(2 * f12 - L - n + 1) ∧
    M.chi2DiagPoly.coeff 4 = f12 - L + n ∧
    M.chi2DiagPoly.coeff 5 = -n ∧
    M.chi2DiagPoly.coeff 6 = 1 := by
  dsimp only
  have htop : M.slice M.botFlat Finset.univ 3 = {Finset.univ} :=
    M.slice_top_of_eq M.isFlat_univ (Finset.subset_univ _) (by
      change M.rank - M.rk M.botFlat = 3; rw [hr, M.rk_botFlat])
  have hc3_bot : M.c3 M.botFlat Finset.univ = 1 := by rw [c3, htop]; simp
  have hc13_bot : M.c13 M.botFlat Finset.univ = M.c1 M.botFlat Finset.univ := by
    rw [c13, htop, Finset.sum_singleton]
  have hc23_bot : M.c23 M.botFlat Finset.univ = M.c2 M.botFlat Finset.univ := by
    rw [c23, htop, Finset.sum_singleton]
  have hc123_bot : M.c123 M.botFlat Finset.univ = M.c12 M.botFlat Finset.univ := by
    rw [c123, htop, Finset.sum_singleton]
  have hsum1_c1 : ∑ F ∈ M.slice M.botFlat Finset.univ 1, M.c1 F Finset.univ =
      M.c12 M.botFlat Finset.univ := M.sum_c1_slice1 _ _
  have hsum1_c2 : ∑ F ∈ M.slice M.botFlat Finset.univ 1, M.c2 F Finset.univ =
      M.c1 M.botFlat Finset.univ := by rw [M.sum_c2_slice1, hc13_bot]
  have hsum1_c12 : ∑ F ∈ M.slice M.botFlat Finset.univ 1, M.c12 F Finset.univ =
      M.c12 M.botFlat Finset.univ := by rw [M.sum_c12_slice1, hc123_bot]
  have hsum2_c1 : ∑ F ∈ M.slice M.botFlat Finset.univ 2, M.c1 F Finset.univ =
      M.c2 M.botFlat Finset.univ := by rw [M.sum_c1_slice2, hc23_bot]
  have hform : ∀ k : ℕ, M.chi2DiagPoly.coeff k =
      (if 6 = k then 1 else 0) +
      (if 5 = k then - M.c1 M.botFlat Finset.univ else 0) +
      (if 4 = k then M.c12 M.botFlat Finset.univ - M.c2 M.botFlat Finset.univ + M.c1 M.botFlat Finset.univ else 0) +
      (if 3 = k then -(M.c12 M.botFlat Finset.univ - M.c2 M.botFlat Finset.univ - M.c1 M.botFlat Finset.univ + 1) -
        M.c12 M.botFlat Finset.univ else 0) +
      (if 2 = k then (M.c12 M.botFlat Finset.univ - M.c1 M.botFlat Finset.univ) + M.c2 M.botFlat Finset.univ else 0) +
      (if 1 = k then - M.c2 M.botFlat Finset.univ else 0) +
      (if 0 = k then 1 else 0) := by
    intro k
    rw [M.chi2DiagPoly_coeff_eq_slice_sum, hr]
    have hmu03 : M.mu M.botFlat Finset.univ =
        -(M.c12 M.botFlat Finset.univ - M.c2 M.botFlat Finset.univ - M.c1 M.botFlat Finset.univ + 1) :=
      M.mu_rk3 M.isFlat_botFlat M.isFlat_univ (Finset.subset_univ _) (by
        change M.rank - M.rk M.botFlat = 3; rw [hr, M.rk_botFlat])
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      M.slice_zero M.isFlat_botFlat (Finset.subset_univ _), htop, Finset.sum_singleton,
      M.mu_self M.isFlat_botFlat, M.sum_slice_mu_one M.isFlat_botFlat,
      M.sum_slice_mu_two M.isFlat_botFlat, hmu03, M.sum_slice_mu_zero M.isFlat_univ]
    have h1 :
        ∑ F ∈ M.slice M.botFlat Finset.univ 1,
          (((if 2 + 2 = k then ∑ G ∈ M.slice F Finset.univ 0, M.mu F G else 0) +
            (if 2 + 1 = k then ∑ G ∈ M.slice F Finset.univ 1, M.mu F G else 0)) +
           (if 2 + 0 = k then ∑ G ∈ M.slice F Finset.univ 2, M.mu F G else 0)) =
        (if 4 = k then M.c1 M.botFlat Finset.univ else 0) +
        (if 3 = k then - M.c12 M.botFlat Finset.univ else 0) +
        (if 2 = k then M.c12 M.botFlat Finset.univ - M.c1 M.botFlat Finset.univ else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · split_ifs
          · have hc : ∀ F ∈ M.slice M.botFlat Finset.univ 1, ∑ G ∈ M.slice F Finset.univ 0, M.mu F G = 1 :=
              fun F hF => M.sum_slice_mu_zero ((M.mem_slice_iff).mp hF).1
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
          · simp
        · split_ifs
          · have hc : ∀ F ∈ M.slice M.botFlat Finset.univ 1,
                ∑ G ∈ M.slice F Finset.univ 1, M.mu F G = - M.c1 F Finset.univ :=
              fun F hF => M.sum_slice_mu_one ((M.mem_slice_iff).mp hF).1
            rw [Finset.sum_congr rfl hc, Finset.sum_neg_distrib, hsum1_c1]
          · simp
      · split_ifs
        · have hc : ∀ F ∈ M.slice M.botFlat Finset.univ 1,
              ∑ G ∈ M.slice F Finset.univ 2, M.mu F G = M.c12 F Finset.univ - M.c2 F Finset.univ :=
            fun F hF => M.sum_slice_mu_two ((M.mem_slice_iff).mp hF).1
          rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, hsum1_c12, hsum1_c2]
        · simp
    have h2 :
        ∑ F ∈ M.slice M.botFlat Finset.univ 2,
          ((if 1 + 1 = k then ∑ G ∈ M.slice F Finset.univ 0, M.mu F G else 0) +
           (if 1 + 0 = k then ∑ G ∈ M.slice F Finset.univ 1, M.mu F G else 0)) =
        (if 2 = k then M.c2 M.botFlat Finset.univ else 0) +
        (if 1 = k then - M.c2 M.botFlat Finset.univ else 0) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · split_ifs
        · have hc : ∀ F ∈ M.slice M.botFlat Finset.univ 2, ∑ G ∈ M.slice F Finset.univ 0, M.mu F G = 1 :=
            fun F hF => M.sum_slice_mu_zero ((M.mem_slice_iff).mp hF).1
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
        · simp
      · split_ifs
        · have hc : ∀ F ∈ M.slice M.botFlat Finset.univ 2,
              ∑ G ∈ M.slice F Finset.univ 1, M.mu F G = - M.c1 F Finset.univ :=
            fun F hF => M.sum_slice_mu_one ((M.mem_slice_iff).mp hF).1
          rw [Finset.sum_congr rfl hc, Finset.sum_neg_distrib, hsum2_c1]
        · simp
    rw [h1, h2]
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> (simp; try ring)
  refine ⟨by rw [hform 0]; simp, by rw [hform 1]; simp, by rw [hform 2]; simp; ring,
    by rw [hform 3]; simp; ring, by rw [hform 4]; simp, by rw [hform 5]; simp,
    by rw [hform 6]; simp⟩

lemma chi2DiagPoly_rk4_coeffs (M : FinMatroid α) (hS : M.IsSimple) (hr : M.rank = 4) :
    let f1 := M.c1 ∅ Finset.univ
    let f2 := M.c2 ∅ Finset.univ
    let f12 := M.c12 ∅ Finset.univ
    let f3 := M.c3 ∅ Finset.univ
    let f13 := M.c13 ∅ Finset.univ
    let f23 := M.c23 ∅ Finset.univ
    let f123 := M.c123 ∅ Finset.univ
    M.chi2DiagPoly.coeff 0 = 1 ∧
    M.chi2DiagPoly.coeff 1 = -f3 ∧
    M.chi2DiagPoly.coeff 2 = f3 + f23 - f2 ∧
    M.chi2DiagPoly.coeff 3 = -(f123 - f13 + f23 - f12 + f1) ∧
    M.chi2DiagPoly.coeff 4 = 2 * f123 - f23 - 2 * f13 + f3 - f12 + 2 * f2 + f1 - 1 ∧
    M.chi2DiagPoly.coeff 5 = -(f123 - f23 - f13 + f3 + f12) ∧
    M.chi2DiagPoly.coeff 6 = f12 - f2 + f1 ∧
    M.chi2DiagPoly.coeff 7 = -f1 ∧
    M.chi2DiagPoly.coeff 8 = 1 := by
  dsimp only
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  have hF0 : M.IsFlat ∅ := M.isFlat_empty_of_isSimple hS
  have htop : M.slice ∅ Finset.univ 4 = {Finset.univ} :=
    M.slice_top_of_eq M.isFlat_univ (Finset.subset_univ _) (by
      change M.rank - M.rk ∅ = 4; rw [hr, M.rk_empty])
  have hmu04 : ∑ G ∈ M.slice ∅ Finset.univ 4, M.mu ∅ G =
      M.c123 ∅ Finset.univ - M.c23 ∅ Finset.univ - M.c13 ∅ Finset.univ + M.c3 ∅ Finset.univ -
        M.c12 ∅ Finset.univ + M.c2 ∅ Finset.univ + M.c1 ∅ Finset.univ - 1 := by
    rw [htop, Finset.sum_singleton]
    exact M.mu_rk4 hF0 M.isFlat_univ (Finset.subset_univ _) (by
      change M.rank - M.rk ∅ = 4; rw [hr, M.rk_empty])
  have hsum1_c1 : ∑ F ∈ M.slice ∅ Finset.univ 1, M.c1 F Finset.univ = M.c12 ∅ Finset.univ :=
    M.sum_c1_slice1 _ _
  have hsum1_c2 : ∑ F ∈ M.slice ∅ Finset.univ 1, M.c2 F Finset.univ = M.c13 ∅ Finset.univ :=
    M.sum_c2_slice1 _ _
  have hsum1_c12 : ∑ F ∈ M.slice ∅ Finset.univ 1, M.c12 F Finset.univ = M.c123 ∅ Finset.univ :=
    M.sum_c12_slice1 _ _
  have hsum1_c3 : ∑ F ∈ M.slice ∅ Finset.univ 1, M.c3 F Finset.univ = M.c1 ∅ Finset.univ := by
    have hcongr : ∀ F ∈ M.slice ∅ Finset.univ 1, M.c3 F Finset.univ = 1 := fun F hF => by
      have hf := (M.mem_slice_iff).mp hF
      rw [c3, M.slice_top_of_eq M.isFlat_univ (Finset.subset_univ F) (by
        change M.rank - M.rk F = 3; rw [hr, hf.2.2.2, M.rk_empty])]
      simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have hsum1_c13 : ∑ F ∈ M.slice ∅ Finset.univ 1, M.c13 F Finset.univ = M.c12 ∅ Finset.univ := by
    have hcongr : ∀ F ∈ M.slice ∅ Finset.univ 1, M.c13 F Finset.univ = M.c1 F Finset.univ :=
      fun F hF => by
        have hf := (M.mem_slice_iff).mp hF
        rw [c13, M.slice_top_of_eq M.isFlat_univ (Finset.subset_univ F) (by
          change M.rank - M.rk F = 3; rw [hr, hf.2.2.2, M.rk_empty]), Finset.sum_singleton]
    rw [Finset.sum_congr rfl hcongr, hsum1_c1]
  have hsum1_c23 : ∑ F ∈ M.slice ∅ Finset.univ 1, M.c23 F Finset.univ = M.c13 ∅ Finset.univ := by
    have hcongr : ∀ F ∈ M.slice ∅ Finset.univ 1, M.c23 F Finset.univ = M.c2 F Finset.univ :=
      fun F hF => by
        have hf := (M.mem_slice_iff).mp hF
        rw [c23, M.slice_top_of_eq M.isFlat_univ (Finset.subset_univ F) (by
          change M.rank - M.rk F = 3; rw [hr, hf.2.2.2, M.rk_empty]), Finset.sum_singleton]
    rw [Finset.sum_congr rfl hcongr, hsum1_c2]
  have hsum1_c123 : ∑ F ∈ M.slice ∅ Finset.univ 1, M.c123 F Finset.univ = M.c123 ∅ Finset.univ := by
    have hcongr : ∀ F ∈ M.slice ∅ Finset.univ 1, M.c123 F Finset.univ = M.c12 F Finset.univ :=
      fun F hF => by
        have hf := (M.mem_slice_iff).mp hF
        rw [c123, M.slice_top_of_eq M.isFlat_univ (Finset.subset_univ F) (by
          change M.rank - M.rk F = 3; rw [hr, hf.2.2.2, M.rk_empty]), Finset.sum_singleton]
    rw [Finset.sum_congr rfl hcongr, hsum1_c12]
  have hsum2_c1 : ∑ F ∈ M.slice ∅ Finset.univ 2, M.c1 F Finset.univ = M.c23 ∅ Finset.univ :=
    M.sum_c1_slice2 _ _
  have hsum2_c2 : ∑ F ∈ M.slice ∅ Finset.univ 2, M.c2 F Finset.univ = M.c2 ∅ Finset.univ := by
    have hcongr : ∀ F ∈ M.slice ∅ Finset.univ 2, M.c2 F Finset.univ = 1 := fun F hF => by
      have hf := (M.mem_slice_iff).mp hF
      rw [c2, M.slice_top_of_eq M.isFlat_univ (Finset.subset_univ F) (by
        change M.rank - M.rk F = 2; rw [hr, hf.2.2.2, M.rk_empty])]
      simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have hsum2_c12 : ∑ F ∈ M.slice ∅ Finset.univ 2, M.c12 F Finset.univ = M.c23 ∅ Finset.univ := by
    have hcongr : ∀ F ∈ M.slice ∅ Finset.univ 2, M.c12 F Finset.univ = M.c1 F Finset.univ :=
      fun F hF => by
        have hf := (M.mem_slice_iff).mp hF
        rw [c12, M.slice_top_of_eq M.isFlat_univ (Finset.subset_univ F) (by
          change M.rank - M.rk F = 2; rw [hr, hf.2.2.2, M.rk_empty]), Finset.sum_singleton]
    rw [Finset.sum_congr rfl hcongr, hsum2_c1]
  have hsum3_c1 : ∑ F ∈ M.slice ∅ Finset.univ 3, M.c1 F Finset.univ = M.c3 ∅ Finset.univ := by
    have hcongr : ∀ F ∈ M.slice ∅ Finset.univ 3, M.c1 F Finset.univ = 1 := fun F hF => by
      have hf := (M.mem_slice_iff).mp hF
      rw [c1, M.slice_top_of_eq M.isFlat_univ (Finset.subset_univ F) (by
        change M.rank - M.rk F = 1; rw [hr, hf.2.2.2, M.rk_empty])]
      simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have hform : ∀ k : ℕ, M.chi2DiagPoly.coeff k =
      (if 8 = k then 1 else 0) +
      (if 7 = k then - M.c1 ∅ Finset.univ else 0) +
      (if 6 = k then (M.c12 ∅ Finset.univ - M.c2 ∅ Finset.univ) + M.c1 ∅ Finset.univ else 0) +
      (if 5 = k then -(M.c123 ∅ Finset.univ - M.c23 ∅ Finset.univ - M.c13 ∅ Finset.univ + M.c3 ∅ Finset.univ) -
        M.c12 ∅ Finset.univ else 0) +
      (if 4 = k then (M.c123 ∅ Finset.univ - M.c23 ∅ Finset.univ - M.c13 ∅ Finset.univ + M.c3 ∅ Finset.univ -
        M.c12 ∅ Finset.univ + M.c2 ∅ Finset.univ + M.c1 ∅ Finset.univ - 1) +
        (M.c123 ∅ Finset.univ - M.c13 ∅ Finset.univ) + M.c2 ∅ Finset.univ else 0) +
      (if 3 = k then -(M.c123 ∅ Finset.univ - M.c13 ∅ Finset.univ - M.c12 ∅ Finset.univ + M.c1 ∅ Finset.univ) -
        M.c23 ∅ Finset.univ else 0) +
      (if 2 = k then (M.c23 ∅ Finset.univ - M.c2 ∅ Finset.univ) + M.c3 ∅ Finset.univ else 0) +
      (if 1 = k then - M.c3 ∅ Finset.univ else 0) +
      (if 0 = k then 1 else 0) := by
    intro k
    rw [M.chi2DiagPoly_coeff_eq_slice_sum, hr, hbot]
    have hmu04' : M.mu ∅ Finset.univ =
        M.c123 ∅ Finset.univ - M.c23 ∅ Finset.univ - M.c13 ∅ Finset.univ + M.c3 ∅ Finset.univ -
          M.c12 ∅ Finset.univ + M.c2 ∅ Finset.univ + M.c1 ∅ Finset.univ - 1 :=
      M.mu_rk4 hF0 M.isFlat_univ (Finset.subset_univ _) (by
        change M.rank - M.rk ∅ = 4; rw [hr, M.rk_empty])
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      M.slice_zero hF0 (Finset.subset_univ _), htop, Finset.sum_singleton,
      M.mu_self hF0, M.sum_slice_mu_one hF0, M.sum_slice_mu_two hF0,
      M.sum_slice_mu_three hF0, hmu04', M.sum_slice_mu_zero M.isFlat_univ]
    have h1 :
        ∑ F ∈ M.slice ∅ Finset.univ 1,
          ((((if 3 + 3 = k then ∑ G ∈ M.slice F Finset.univ 0, M.mu F G else 0) +
             (if 3 + 2 = k then ∑ G ∈ M.slice F Finset.univ 1, M.mu F G else 0)) +
            (if 3 + 1 = k then ∑ G ∈ M.slice F Finset.univ 2, M.mu F G else 0)) +
           (if 3 + 0 = k then ∑ G ∈ M.slice F Finset.univ 3, M.mu F G else 0)) =
        (if 6 = k then M.c1 ∅ Finset.univ else 0) +
        (if 5 = k then - M.c12 ∅ Finset.univ else 0) +
        (if 4 = k then M.c123 ∅ Finset.univ - M.c13 ∅ Finset.univ else 0) +
        (if 3 = k then -(M.c123 ∅ Finset.univ - M.c13 ∅ Finset.univ - M.c12 ∅ Finset.univ + M.c1 ∅ Finset.univ) else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · congr 1
          · split_ifs
            · have hc : ∀ F ∈ M.slice ∅ Finset.univ 1, ∑ G ∈ M.slice F Finset.univ 0, M.mu F G = 1 :=
                fun F hF => M.sum_slice_mu_zero ((M.mem_slice_iff).mp hF).1
              rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
            · simp
          · split_ifs
            · have hc : ∀ F ∈ M.slice ∅ Finset.univ 1,
                  ∑ G ∈ M.slice F Finset.univ 1, M.mu F G = - M.c1 F Finset.univ :=
                fun F hF => M.sum_slice_mu_one ((M.mem_slice_iff).mp hF).1
              rw [Finset.sum_congr rfl hc, Finset.sum_neg_distrib, hsum1_c1]
            · simp
        · split_ifs
          · have hc : ∀ F ∈ M.slice ∅ Finset.univ 1,
                ∑ G ∈ M.slice F Finset.univ 2, M.mu F G = M.c12 F Finset.univ - M.c2 F Finset.univ :=
              fun F hF => M.sum_slice_mu_two ((M.mem_slice_iff).mp hF).1
            rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, hsum1_c12, hsum1_c2]
          · simp
      · split_ifs
        · have hc : ∀ F ∈ M.slice ∅ Finset.univ 1,
              ∑ G ∈ M.slice F Finset.univ 3, M.mu F G =
                -(M.c123 F Finset.univ - M.c23 F Finset.univ - M.c13 F Finset.univ + M.c3 F Finset.univ) :=
            fun F hF => M.sum_slice_mu_three ((M.mem_slice_iff).mp hF).1
          rw [Finset.sum_congr rfl hc, Finset.sum_neg_distrib]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            hsum1_c123, hsum1_c23, hsum1_c13, hsum1_c3]
        · simp
    have h2 :
        ∑ F ∈ M.slice ∅ Finset.univ 2,
          (((if 2 + 2 = k then ∑ G ∈ M.slice F Finset.univ 0, M.mu F G else 0) +
            (if 2 + 1 = k then ∑ G ∈ M.slice F Finset.univ 1, M.mu F G else 0)) +
           (if 2 + 0 = k then ∑ G ∈ M.slice F Finset.univ 2, M.mu F G else 0)) =
        (if 4 = k then M.c2 ∅ Finset.univ else 0) +
        (if 3 = k then - M.c23 ∅ Finset.univ else 0) +
        (if 2 = k then M.c23 ∅ Finset.univ - M.c2 ∅ Finset.univ else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · split_ifs
          · have hc : ∀ F ∈ M.slice ∅ Finset.univ 2, ∑ G ∈ M.slice F Finset.univ 0, M.mu F G = 1 :=
              fun F hF => M.sum_slice_mu_zero ((M.mem_slice_iff).mp hF).1
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
          · simp
        · split_ifs
          · have hc : ∀ F ∈ M.slice ∅ Finset.univ 2,
                ∑ G ∈ M.slice F Finset.univ 1, M.mu F G = - M.c1 F Finset.univ :=
              fun F hF => M.sum_slice_mu_one ((M.mem_slice_iff).mp hF).1
            rw [Finset.sum_congr rfl hc, Finset.sum_neg_distrib, hsum2_c1]
          · simp
      · split_ifs
        · have hc : ∀ F ∈ M.slice ∅ Finset.univ 2,
              ∑ G ∈ M.slice F Finset.univ 2, M.mu F G = M.c12 F Finset.univ - M.c2 F Finset.univ :=
            fun F hF => M.sum_slice_mu_two ((M.mem_slice_iff).mp hF).1
          rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, hsum2_c12, hsum2_c2]
        · simp
    have h3 :
        ∑ F ∈ M.slice ∅ Finset.univ 3,
          ((if 1 + 1 = k then ∑ G ∈ M.slice F Finset.univ 0, M.mu F G else 0) +
           (if 1 + 0 = k then ∑ G ∈ M.slice F Finset.univ 1, M.mu F G else 0)) =
        (if 2 = k then M.c3 ∅ Finset.univ else 0) +
        (if 1 = k then - M.c3 ∅ Finset.univ else 0) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · split_ifs
        · have hc : ∀ F ∈ M.slice ∅ Finset.univ 3, ∑ G ∈ M.slice F Finset.univ 0, M.mu F G = 1 :=
            fun F hF => M.sum_slice_mu_zero ((M.mem_slice_iff).mp hF).1
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
        · simp
      · split_ifs
        · have hc : ∀ F ∈ M.slice ∅ Finset.univ 3,
              ∑ G ∈ M.slice F Finset.univ 1, M.mu F G = - M.c1 F Finset.univ :=
            fun F hF => M.sum_slice_mu_one ((M.mem_slice_iff).mp hF).1
          rw [Finset.sum_congr rfl hc, Finset.sum_neg_distrib, hsum3_c1]
        · simp
    rw [h1, h2, h3]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> (simp; try ring)
  refine ⟨by rw [hform 0]; simp, by rw [hform 1]; simp, by rw [hform 2]; simp; ring,
    by rw [hform 3]; simp; ring, by rw [hform 4]; simp; ring, by rw [hform 5]; simp; ring,
    by rw [hform 6]; simp, by rw [hform 7]; simp, by rw [hform 8]; simp⟩

end Helpers

/-! ### 7. Calibration Proof on `U_{2, 3}` -/

theorem chi2DiagPoly_u23_calibration_proof :
    ∀ (M : FinMatroid (Fin 3)),
      (∀ A : Finset (Fin 3), M.rk A = min 2 A.card) →
      M.chi2DiagPoly =
        1 - 3 * Polynomial.X + 5 * Polynomial.X ^ 2 - 3 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  intro M hrk
  have hS : M.IsSimple := fun A hA => by rw [hrk A]; omega
  have hr : M.rank = 2 := by change M.rk Finset.univ = 2; rw [hrk]; decide
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  have hs1 : M.slice ∅ Finset.univ 1 = Finset.univ.image (fun x : Fin 3 => ({x} : Finset (Fin 3))) := by
    ext H
    simp only [mem_slice_iff, Finset.empty_subset, Finset.subset_univ, true_and, M.rk_empty,
      zero_add, Finset.mem_image, Finset.mem_univ]
    constructor
    · rintro ⟨_, hH1⟩
      rw [hrk H] at hH1
      have hcard1 : H.card = 1 := by omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨?_, by rw [hrk]; simp⟩
      intro y hy
      rw [hrk, hrk, Finset.card_singleton, Finset.card_insert_of_notMem hy, Finset.card_singleton]
      decide
  have hc1 : M.c1 M.botFlat Finset.univ = 3 := by
    rw [c1, hbot, hs1, Finset.card_image_of_injective _ Finset.singleton_injective]
    decide
  have hpoly := M.chi2DiagPoly_rk2 hr
  dsimp only at hpoly
  rw [hc1] at hpoly
  rw [hpoly]
  norm_num

end LwwConj47.FinMatroid
