module

public import LwwConj47.Lattice
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases

/-!
# Theorem 1: Log-Concavity of `χ_M^2(t, t)` for Every Matroid of Rank `≤ 3`

1. Proves de Bruijn–Erdős (`n ≤ L`) in every rank-3 matroid via Gram positivity over `ℚ`
   (`B B^T = diag(deg(p) - 1) + 1 1^T > 0`).
2. Proves the two elementary rank-3 incidence bounds `L ≤ w₂` and `2 * w₂ ≤ n * (n - 1)`.
3. Verifies strict sign alternation, degree bound `2r`, log-concavity for all `r ≤ 3`, and strict
   log-concavity for `2 ≤ r ≤ 3`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace LwwConj47.RankLe3

open LwwConj47.FinMatroid

section Helpers

/-! ### 1. De Bruijn–Erdős Inequality (`|V| ≤ |L|`) via Gram Positivity over `ℚ` -/

private theorem incidence_rows_linearIndependent
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (R : ι → κ → Prop) [DecidableRel R]
    (hdeg : ∀ i : ι, 2 ≤ (Finset.univ.filter (fun j => R i j)).card)
    (hpair : ∀ i₁ i₂ : ι, i₁ ≠ i₂ →
      (Finset.univ.filter (fun j => R i₁ j ∧ R i₂ j)).card = 1) :
    LinearIndependent ℚ (fun (i : ι) (j : κ) => if R i j then (1 : ℚ) else 0) := by
  let B : ι → κ → ℚ := fun i j => if R i j then 1 else 0
  have hgram : ∀ i₁ i₂ : ι,
      ∑ j : κ, B i₁ j * B i₂ j =
        if i₁ = i₂ then ((Finset.univ.filter (fun j => R i₁ j)).card : ℚ) else 1 := by
    intro i₁ i₂
    by_cases heq : i₁ = i₂
    · subst heq
      simp only [↓reduceIte, B]
      calc ∑ j : κ, (if R i₁ j then (1 : ℚ) else 0) * (if R i₁ j then 1 else 0)
            = ∑ j : κ, if R i₁ j then (1 : ℚ) else 0 := by
              refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          _ = ((Finset.univ.filter (fun j => R i₁ j)).card : ℚ) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    · simp only [heq, ↓reduceIte, B]
      have h1 : ∑ j : κ, (if R i₁ j then (1 : ℚ) else 0) * (if R i₂ j then (1 : ℚ) else 0) =
          ∑ j : κ, if R i₁ j ∧ R i₂ j then (1 : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun j _ => by
          by_cases h1 : R i₁ j <;> by_cases h2 : R i₂ j <;> simp [h1, h2]
      rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, hpair i₁ i₂ heq, Nat.cast_one]
  rw [Fintype.linearIndependent_iff]
  intro u hu
  have hzero_j : ∀ j : κ, ∑ i : ι, u i * B i j = 0 := by
    intro j
    have hj := congrFun hu j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B] using hj
  have hquad0 : ∑ j : κ, (∑ i : ι, u i * B i j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hzero_j j, sq, mul_zero]
  have hexpand :
      ∑ j : κ, (∑ i : ι, u i * B i j) ^ 2 =
        (∑ i : ι, (((Finset.univ.filter (fun j => R i j)).card : ℚ) - 1) * (u i) ^ 2) +
          (∑ i : ι, u i) ^ 2 := by
    have hL :
        ∑ j : κ, (∑ i : ι, u i * B i j) ^ 2 =
          ∑ i₁ : ι, ∑ i₂ : ι, u i₁ * u i₂ * (∑ j : κ, B i₁ j * B i₂ j) := by
      calc ∑ j : κ, (∑ i : ι, u i * B i j) ^ 2
            = ∑ j : κ, ∑ i₁ : ι, ∑ i₂ : ι, (u i₁ * B i₁ j) * (u i₂ * B i₂ j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [sq, Finset.sum_mul_sum]
          _ = ∑ i₁ : ι, ∑ j : κ, ∑ i₂ : ι, (u i₁ * B i₁ j) * (u i₂ * B i₂ j) := Finset.sum_comm
          _ = ∑ i₁ : ι, ∑ i₂ : ι, ∑ j : κ, (u i₁ * B i₁ j) * (u i₂ * B i₂ j) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i₁ : ι, ∑ i₂ : ι, u i₁ * u i₂ * (∑ j : κ, B i₁ j * B i₂ j) := by
              refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
    have hR :
        ∑ i₁ : ι, ∑ i₂ : ι, u i₁ * u i₂ * (∑ j : κ, B i₁ j * B i₂ j) =
          (∑ i : ι, (((Finset.univ.filter (fun j => R i j)).card : ℚ) - 1) * (u i) ^ 2) +
            ∑ i₁ : ι, ∑ i₂ : ι, u i₁ * u i₂ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      have hsplit :
          ∑ i₂ : ι, u i₁ * u i₂ * (∑ j : κ, B i₁ j * B i₂ j) =
            ∑ i₂ : ι,
              ((if i₁ = i₂ then (((Finset.univ.filter (fun j => R i₁ j)).card : ℚ) - 1) * (u i₁) ^ 2 else 0) +
                u i₁ * u i₂) := by
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [hgram i₁ i₂]
        by_cases heq : i₁ = i₂
        · subst heq; simp only [↓reduceIte]; ring
        · simp only [heq, ↓reduceIte]; ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i₁]
      simp
    rw [hL, hR, sq, Finset.sum_mul_sum]
  rw [hexpand] at hquad0
  have hsq_nonneg : 0 ≤ (∑ i : ι, u i) ^ 2 := sq_nonneg _
  have hterm_ge : ∀ i : ι, (u i) ^ 2 ≤
      (((Finset.univ.filter (fun j => R i j)).card : ℚ) - 1) * (u i) ^ 2 := by
    intro i
    have hd : (2 : ℚ) ≤ ((Finset.univ.filter (fun j => R i j)).card : ℚ) := by
      exact_mod_cast hdeg i
    nlinarith [sq_nonneg (u i)]
  have hsum_le : ∑ i : ι, (u i) ^ 2 ≤ 0 := by
    have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm_ge i)
    linarith
  have hsum_eq0 : ∑ i : ι, (u i) ^ 2 = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun i _ => sq_nonneg (u i))
  intro i
  have hsq0 : (u i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (u k))).mp hsum_eq0 i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq0

private theorem card_le_of_pair_unique
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (R : ι → κ → Prop) [DecidableRel R]
    (hdeg : ∀ i : ι, 2 ≤ (Finset.univ.filter (fun j => R i j)).card)
    (hpair : ∀ i₁ i₂ : ι, i₁ ≠ i₂ →
      (Finset.univ.filter (fun j => R i₁ j ∧ R i₂ j)).card = 1) :
    Fintype.card ι ≤ Fintype.card κ := by
  have hli := incidence_rows_linearIndependent R hdeg hpair
  exact (Pi.basisFun ℚ κ).card_le_card_of_linearIndependent hli

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma rank3_atom_deg_ge_two (M : FinMatroid α) (hr : M.rank = 3)
    (P : {P // P ∈ M.slice M.botFlat Finset.univ 1}) :
    2 ≤ (Finset.univ.filter (fun H : {H // H ∈ M.slice M.botFlat Finset.univ 2} => P.1 ⊆ H.1)).card := by
  have hp := (M.mem_slice_iff).mp P.2
  have h2 := M.card_slice_one_ge_two hp.1 M.isFlat_univ (Finset.subset_univ P.1) (by
    change 2 ≤ M.rank - M.rk P.1; rw [hr, hp.2.2.2, M.rk_botFlat])
  have hsub : M.slice P.1 Finset.univ 1 ⊆
      (Finset.univ.filter (fun H : {H // H ∈ M.slice M.botFlat Finset.univ 2} => P.1 ⊆ H.1)).image Subtype.val := by
    intro H hH
    have hh := (M.mem_slice_iff).mp hH
    have hH2 : H ∈ M.slice M.botFlat Finset.univ 2 :=
      (M.mem_slice_iff).mpr ⟨hh.1, hp.2.1.trans hh.2.1, hh.2.2.1, by omega⟩
    exact Finset.mem_image.mpr ⟨⟨H, hH2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2.1⟩, rfl⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
  omega

private lemma rank3_two_atoms_unique_line (M : FinMatroid α)
    (P₁ P₂ : {P // P ∈ M.slice M.botFlat Finset.univ 1}) (hne : P₁ ≠ P₂) :
    (Finset.univ.filter (fun H : {H // H ∈ M.slice M.botFlat Finset.univ 2} =>
      P₁.1 ⊆ H.1 ∧ P₂.1 ⊆ H.1)).card = 1 := by
  have hF := M.isFlat_botFlat
  have hp1 := (M.mem_slice_iff).mp P₁.2
  have hp2 := (M.mem_slice_iff).mp P₂.2
  have hne_val : P₁.1 ≠ P₂.1 := fun h => hne (Subtype.ext h)
  have hnot_sub : ¬(P₂.1 ⊆ P₁.1) := by
    intro hsub
    exact hne_val (M.eq_of_subset_of_rk_eq hp2.1 hsub (by omega)).symm
  obtain ⟨x, hx2, hx1⟩ := Finset.not_subset.mp hnot_sub
  have hxF : x ∉ M.botFlat := fun hxF => hx1 (hp1.2.1 hxF)
  let H₀ := M.cl (insert x P₁.1)
  have hH₀_mem : H₀ ∈ M.slice M.botFlat Finset.univ 2 := (M.mem_slice_iff).mpr
    ⟨M.isFlat_cl _, hp1.2.1.trans ((Finset.subset_insert x P₁.1).trans (M.subset_cl _)),
     Finset.subset_univ _, by rw [M.rk_cl_insert_eq_succ hp1.1 hx1, hp1.2.2.2]⟩
  have hP₁H₀ : P₁.1 ⊆ H₀ := (Finset.subset_insert x P₁.1).trans (M.subset_cl _)
  have hP₂_eq : M.cl (insert x M.botFlat) = P₂.1 := by
    have hsub : M.cl (insert x M.botFlat) ⊆ P₂.1 :=
      M.cl_subset_of_isFlat hp2.1 (Finset.insert_subset hx2 hp2.2.1)
    exact M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hsub
      (by rw [M.rk_cl_insert_eq_succ hF hxF, hp2.2.2.2])
  have hP₂H₀ : P₂.1 ⊆ H₀ := by
    rw [← hP₂_eq]
    exact M.cl_subset_of_isFlat (M.isFlat_cl _)
      (Finset.insert_subset (M.subset_cl _ (Finset.mem_insert_self x P₁.1)) (hp1.2.1.trans hP₁H₀))
  have heq_sing :
      Finset.univ.filter (fun H : {H // H ∈ M.slice M.botFlat Finset.univ 2} =>
        P₁.1 ⊆ H.1 ∧ P₂.1 ⊆ H.1) = {⟨H₀, hH₀_mem⟩} := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have hh := (M.mem_slice_iff).mp H.2
      have hH₀H : H₀ ⊆ H.1 := M.cl_subset_of_isFlat hh.1 (Finset.insert_subset (h2 hx2) h1)
      have hH₀rk : M.rk H₀ = M.rk H.1 := by
        rw [((M.mem_slice_iff).mp hH₀_mem).2.2.2, hh.2.2.2]
      exact Subtype.ext (M.eq_of_subset_of_rk_eq (M.isFlat_cl _) hH₀H hH₀rk).symm
    · rintro rfl
      exact ⟨hP₁H₀, hP₂H₀⟩
  rw [heq_sing, Finset.card_singleton]

private lemma rank3_inequalities (M : FinMatroid α) (hr : M.rank = 3) :
    let n := M.c1 M.botFlat Finset.univ
    let L := M.c2 M.botFlat Finset.univ
    let w2 := M.c12 M.botFlat Finset.univ - M.c2 M.botFlat Finset.univ
    3 ≤ n ∧ n ≤ L ∧ L ≤ w2 ∧ 2 * w2 ≤ n * (n - 1) := by
  dsimp only
  have hn3 : 3 ≤ M.c1 M.botFlat Finset.univ := by
    have h := M.card_slice_one_ge_three M.isFlat_botFlat M.isFlat_univ (Finset.subset_univ _) (by
      change 3 ≤ M.rank - M.rk M.botFlat; rw [hr, M.rk_botFlat])
    unfold c1; exact_mod_cast h
  have hnL : M.c1 M.botFlat Finset.univ ≤ M.c2 M.botFlat Finset.univ := by
    have h := card_le_of_pair_unique
      (fun (P : {P // P ∈ M.slice M.botFlat Finset.univ 1})
           (H : {H // H ∈ M.slice M.botFlat Finset.univ 2}) => P.1 ⊆ H.1)
      (rank3_atom_deg_ge_two M hr) (rank3_two_atoms_unique_line M)
    simp only [Fintype.card_coe] at h
    unfold c1 c2; exact_mod_cast h
  have hline_ge2 : ∀ H ∈ M.slice M.botFlat Finset.univ 2, 2 ≤ M.c1 M.botFlat H := by
    intro H hH
    have hh := (M.mem_slice_iff).mp hH
    have h := M.card_slice_one_ge_two M.isFlat_botFlat hh.1 hh.2.1 (by omega)
    unfold c1; exact_mod_cast h
  have hLw2 : M.c2 M.botFlat Finset.univ ≤ M.c12 M.botFlat Finset.univ - M.c2 M.botFlat Finset.univ := by
    have hsum : ∑ _H ∈ M.slice M.botFlat Finset.univ 2, (2 : ℤ) ≤
        ∑ H ∈ M.slice M.botFlat Finset.univ 2, M.c1 M.botFlat H :=
      Finset.sum_le_sum hline_ge2
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    change M.c2 M.botFlat Finset.univ * 2 ≤ M.c12 M.botFlat Finset.univ at hsum
    linarith
  have hw2_ub : 2 * (M.c12 M.botFlat Finset.univ - M.c2 M.botFlat Finset.univ) ≤
      M.c1 M.botFlat Finset.univ * (M.c1 M.botFlat Finset.univ - 1) := by
    -- Double-count ordered pairs `(P₁, P₂)` of distinct points by their unique containing line `H`.
    let V := M.slice M.botFlat Finset.univ 1
    let Ls := M.slice M.botFlat Finset.univ 2
    let Pairs := (V ×ˢ V).filter (fun p => p.1 ≠ p.2)
    have hcard_pairs : (Pairs.card : ℤ) =
        M.c1 M.botFlat Finset.univ * (M.c1 M.botFlat Finset.univ - 1) := by
      have hdiag : (V ×ˢ V).filter (fun p => p.1 = p.2) = V.image (fun P => (P, P)) := by
        ext ⟨P₁, P₂⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        exact ⟨fun ⟨⟨h1, _⟩, heq⟩ => ⟨P₁, h1, by simp [heq]⟩,
          fun ⟨P, hP, h⟩ => by injection h with h1 h2; subst h1; subst h2; exact ⟨⟨hP, hP⟩, rfl⟩⟩
      have hsplit := Finset.sum_filter_add_sum_filter_not (V ×ˢ V) (fun p => p.1 = p.2) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsplit
      rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => by injection h),
        Finset.card_product] at hsplit
      have hPairs : Pairs.card + V.card = V.card * V.card := by
        have : (V ×ˢ V).filter (fun p => ¬ p.1 = p.2) = Pairs := rfl
        rw [this] at hsplit; omega
      have hz := congrArg (fun x : ℕ => (x : ℤ)) hPairs
      push_cast at hz
      change (Pairs.card : ℤ) + M.c1 M.botFlat Finset.univ =
        M.c1 M.botFlat Finset.univ * M.c1 M.botFlat Finset.univ at hz
      linarith
    -- Every ordered pair `(P₁, P₂)` with `P₁ ≠ P₂` lies in a unique `H ∈ Ls`.
    have hpair_count : ∀ p ∈ Pairs,
        (Ls.filter (fun H => p.1 ⊆ H ∧ p.2 ⊆ H)).card = 1 := by
      intro ⟨P₁, P₂⟩ hp
      simp only [Pairs, Finset.mem_filter, Finset.mem_product] at hp
      have h1 := rank3_two_atoms_unique_line M ⟨P₁, hp.1.1⟩ ⟨P₂, hp.1.2⟩
        (fun h => hp.2 (congrArg Subtype.val h))
      have him : Ls.filter (fun H => P₁ ⊆ H ∧ P₂ ⊆ H) =
          (Finset.univ.filter (fun H : {H // H ∈ Ls} => P₁ ⊆ H.1 ∧ P₂ ⊆ H.1)).image Subtype.val := by
        ext H
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hH, h12⟩ => ⟨⟨H, hH⟩, h12, rfl⟩,
          fun ⟨⟨H', hH'⟩, h12, h⟩ => h ▸ ⟨hH', h12⟩⟩
      rw [him, Finset.card_image_of_injective _ Subtype.val_injective]
      exact h1
    have hsum_pairs : (Pairs.card : ℤ) =
        ∑ H ∈ Ls, M.c1 M.botFlat H * (M.c1 M.botFlat H - 1) := by
      have hL : (Pairs.card : ℤ) = ∑ p ∈ Pairs, ∑ H ∈ Ls, if p.1 ⊆ H ∧ p.2 ⊆ H then (1 : ℤ) else 0 := by
        calc (Pairs.card : ℤ) = ∑ _p ∈ Pairs, (1 : ℤ) := by simp
          _ = ∑ p ∈ Pairs, ((Ls.filter (fun H => p.1 ⊆ H ∧ p.2 ⊆ H)).card : ℤ) :=
              Finset.sum_congr rfl fun p hp => by rw [hpair_count p hp]; simp
          _ = ∑ p ∈ Pairs, ∑ H ∈ Ls, if p.1 ⊆ H ∧ p.2 ⊆ H then (1 : ℤ) else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun H hH => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      let VH := M.slice M.botFlat H 1
      have hfilt : Pairs.filter (fun p => p.1 ⊆ H ∧ p.2 ⊆ H) =
          (VH ×ˢ VH).filter (fun p => p.1 ≠ p.2) := by
        ext ⟨P₁, P₂⟩
        have hh := (M.mem_slice_iff).mp hH
        simp only [Pairs, VH, Finset.mem_filter, Finset.mem_product, mem_slice_iff, V]
        constructor
        · rintro ⟨⟨⟨⟨h1, h1b, _, hr1⟩, ⟨h2, h2b, _, hr2⟩⟩, hne⟩, h1H, h2H⟩
          exact ⟨⟨⟨h1, h1b, h1H, hr1⟩, ⟨h2, h2b, h2H, hr2⟩⟩, hne⟩
        · rintro ⟨⟨⟨h1, h1b, h1H, hr1⟩, ⟨h2, h2b, h2H, hr2⟩⟩, hne⟩
          exact ⟨⟨⟨⟨h1, h1b, Finset.subset_univ _, hr1⟩, ⟨h2, h2b, Finset.subset_univ _, hr2⟩⟩, hne⟩,
            h1H, h2H⟩
      rw [hfilt]
      have hdiagH : (VH ×ˢ VH).filter (fun p => p.1 = p.2) = VH.image (fun P => (P, P)) := by
        ext ⟨P₁, P₂⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        exact ⟨fun ⟨⟨h1, _⟩, heq⟩ => ⟨P₁, h1, by simp [heq]⟩,
          fun ⟨P, hP, h⟩ => by injection h with h1 h2; subst h1; subst h2; exact ⟨⟨hP, hP⟩, rfl⟩⟩
      have hsplitH := Finset.sum_filter_add_sum_filter_not (VH ×ˢ VH) (fun p => p.1 = p.2) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsplitH
      rw [hdiagH, Finset.card_image_of_injective _ (fun _ _ h => by injection h),
        Finset.card_product] at hsplitH
      have hHcard : ((VH ×ˢ VH).filter (fun p => p.1 ≠ p.2)).card + VH.card = VH.card * VH.card := by
        have : (VH ×ˢ VH).filter (fun p => ¬ p.1 = p.2) = (VH ×ˢ VH).filter (fun p => p.1 ≠ p.2) := rfl
        rw [this] at hsplitH; omega
      have hz := congrArg (fun x : ℕ => (x : ℤ)) hHcard
      push_cast at hz
      change (((VH ×ˢ VH).filter (fun p => p.1 ≠ p.2)).card : ℤ) + M.c1 M.botFlat H =
        M.c1 M.botFlat H * M.c1 M.botFlat H at hz
      linarith
    have hterm : ∀ H ∈ Ls, 2 * (M.c1 M.botFlat H - 1) ≤ M.c1 M.botFlat H * (M.c1 M.botFlat H - 1) := by
      intro H hH
      have h2 := hline_ge2 H hH
      nlinarith
    have hle := Finset.sum_le_sum hterm
    rw [← hsum_pairs, hcard_pairs] at hle
    have hLHS : ∑ H ∈ Ls, 2 * (M.c1 M.botFlat H - 1) =
        2 * (M.c12 M.botFlat Finset.univ - M.c2 M.botFlat Finset.univ) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    linarith
  exact ⟨hn3, hnL, hLw2, hw2_ub⟩

end Helpers

/-! ### 2. Main Rank `≤ 3` Log-Concavity Theorems (No Section `α` Variable in Scope) -/

theorem chi2DiagPoly_logConcave_of_rank_le_three_proof :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank ≤ 3 →
      (∀ k ≤ 2 * M.rank, 0 < (-1 : ℤ) ^ k * M.chi2DiagPoly.coeff k) ∧
      (∀ k, 2 * M.rank < k → M.chi2DiagPoly.coeff k = 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        M.chi2DiagPoly.coeff (k - 1) * M.chi2DiagPoly.coeff (k + 1) ≤
          (M.chi2DiagPoly.coeff k) ^ 2) := by
  intro α _ _ M hrle
  have hdeg : ∀ k, 2 * M.rank < k → M.chi2DiagPoly.coeff k = 0 :=
    fun _ hk => M.chi2DiagPoly_coeff_eq_zero_of_gt hk
  have hcases : M.rank = 0 ∨ M.rank = 1 ∨ M.rank = 2 ∨ M.rank = 3 := by omega
  rcases hcases with hr0 | hr1 | hr2 | hr3
  · have hp := M.chi2DiagPoly_rk0 hr0
    refine ⟨?_, hdeg, ?_⟩
    · intro k hk; rw [hr0] at hk; have hk0 : k = 0 := by omega
      subst hk0; rw [hp]; simp
    · intro k hk
      rw [hdeg (k + 1) (by omega), mul_zero]
      exact sq_nonneg _
  · have hp := M.chi2DiagPoly_rk1 hr1
    refine ⟨?_, hdeg, ?_⟩
    · intro k hk; rw [hr1] at hk
      interval_cases k <;> simp [hp, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    · intro k hk
      by_cases hgt : 2 * M.rank < k + 1
      · rw [hdeg (k + 1) hgt, mul_zero]; exact sq_nonneg _
      · rw [hr1] at hgt; have hk1 : k = 1 := by omega
        subst hk1; simp [hp, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  · have hp := M.chi2DiagPoly_rk2 hr2
    dsimp only at hp
    set n := M.c1 M.botFlat Finset.univ
    have hn2 : 2 ≤ n := by
      have h := M.card_slice_one_ge_two M.isFlat_botFlat M.isFlat_univ (Finset.subset_univ _) (by
        change 2 ≤ M.rank - M.rk M.botFlat; rw [hr2, M.rk_botFlat])
      change (2 : ℤ) ≤ ((M.slice M.botFlat Finset.univ 1).card : ℤ)
      exact_mod_cast h
    have hc0 : M.chi2DiagPoly.coeff 0 = 1 := by
      simp only [hp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
    have hc1 : M.chi2DiagPoly.coeff 1 = -n := by
      simp only [hp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
    have hc2 : M.chi2DiagPoly.coeff 2 = 2 * n - 1 := by
      simp only [hp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
    have hc3 : M.chi2DiagPoly.coeff 3 = -n := by
      simp only [hp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
    have hc4 : M.chi2DiagPoly.coeff 4 = 1 := by
      simp only [hp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
    refine ⟨?_, hdeg, ?_⟩
    · intro k hk; rw [hr2] at hk
      interval_cases k
      · simp [hc0]
      · simp [hc1]; omega
      · simp [hc2]; omega
      · simp [hc3]; omega
      · simp [hc4]
    · intro k hk
      by_cases hgt : 2 * M.rank < k + 1
      · rw [hdeg (k + 1) hgt, mul_zero]; exact sq_nonneg _
      · rw [hr2] at hgt
        have hk_le : k ≤ 3 := by omega
        interval_cases k
        · rw [hc0, hc1, hc2]; nlinarith
        · rw [hc1, hc2, hc3]; nlinarith
        · rw [hc2, hc3, hc4]; nlinarith
  · have hc := M.chi2DiagPoly_rk3_coeffs hr3
    have hineq := rank3_inequalities M hr3
    dsimp only at hc hineq
    set n := M.c1 M.botFlat Finset.univ
    set L := M.c2 M.botFlat Finset.univ
    set f12 := M.c12 M.botFlat Finset.univ
    set w2 := f12 - L
    have hf12 : f12 = w2 + L := by omega
    rcases hc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
    rcases hineq with ⟨hn3, hnL, hLw2, hw2_ub⟩
    rw [hf12] at hc2 hc3
    refine ⟨?_, hdeg, ?_⟩
    · intro k hk; rw [hr3] at hk
      interval_cases k
      · simp [hc0]
      · simp [hc1]; omega
      · simp [hc2]; omega
      · simp [hc3]; omega
      · simp [hc4]; omega
      · simp [hc5]; omega
      · simp [hc6]
    · intro k hk
      by_cases hgt : 2 * M.rank < k + 1
      · rw [hdeg (k + 1) hgt, mul_zero]; exact sq_nonneg _
      · rw [hr3] at hgt
        have hk_le : k ≤ 5 := by omega
        interval_cases k
        · rw [hc0, hc1, hc2]
          have hL2 : L ^ 2 - 2 * L ≥ n ^ 2 - 2 * n := by nlinarith
          nlinarith
        · rw [hc1, hc2, hc3]
          nlinarith
        · rw [hc2, hc3, hc4]
          set x := w2 - L
          set y := L - n
          set A := 2 * n + x + 2 * y
          have hx : 0 ≤ x := by omega
          have hy : 0 ≤ y := by omega
          have hA : 0 < A := by omega
          have hdiff : (-(2 * (w2 + L) - L - n + 1)) ^ 2 -
              (w2 + L + L - n) * (w2 + n) =
              2 * A * (x + y + 1) + (x + y + 1) ^ 2 + y ^ 2 := by
            dsimp only [A, x, y]; ring
          nlinarith
        · rw [hc3, hc4, hc5]
          nlinarith
        · rw [hc4, hc5, hc6]
          nlinarith

theorem chi2DiagPoly_strictly_logConcave_of_rank_two_three_proof :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      2 ≤ M.rank → M.rank ≤ 3 →
      ∀ k : ℕ, 1 ≤ k → k < 2 * M.rank →
        M.chi2DiagPoly.coeff (k - 1) * M.chi2DiagPoly.coeff (k + 1) <
          (M.chi2DiagPoly.coeff k) ^ 2 := by
  intro α _ _ M hrge hrle k hk1 hklt
  have h23 : M.rank = 2 ∨ M.rank = 3 := by omega
  rcases h23 with hr2 | hr3
  · have hp := M.chi2DiagPoly_rk2 hr2
    dsimp only at hp
    set n := M.c1 M.botFlat Finset.univ
    have hn2 : 2 ≤ n := by
      have h := M.card_slice_one_ge_two M.isFlat_botFlat M.isFlat_univ (Finset.subset_univ _) (by
        change 2 ≤ M.rank - M.rk M.botFlat; rw [hr2, M.rk_botFlat])
      change (2 : ℤ) ≤ ((M.slice M.botFlat Finset.univ 1).card : ℤ)
      exact_mod_cast h
    have hc0 : M.chi2DiagPoly.coeff 0 = 1 := by
      simp only [hp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
    have hc1 : M.chi2DiagPoly.coeff 1 = -n := by
      simp only [hp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
    have hc2 : M.chi2DiagPoly.coeff 2 = 2 * n - 1 := by
      simp only [hp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
    have hc3 : M.chi2DiagPoly.coeff 3 = -n := by
      simp only [hp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
    have hc4 : M.chi2DiagPoly.coeff 4 = 1 := by
      simp only [hp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]; simp
    rw [hr2] at hklt
    interval_cases k
    · rw [hc0, hc1, hc2]; nlinarith
    · rw [hc1, hc2, hc3]; nlinarith
    · rw [hc2, hc3, hc4]; nlinarith
  · have hc := M.chi2DiagPoly_rk3_coeffs hr3
    have hineq := rank3_inequalities M hr3
    dsimp only at hc hineq
    set n := M.c1 M.botFlat Finset.univ
    set L := M.c2 M.botFlat Finset.univ
    set f12 := M.c12 M.botFlat Finset.univ
    set w2 := f12 - L
    have hf12 : f12 = w2 + L := by omega
    rcases hc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
    rcases hineq with ⟨hn3, hnL, hLw2, hw2_ub⟩
    rw [hf12] at hc2 hc3
    rw [hr3] at hklt
    interval_cases k
    · rw [hc0, hc1, hc2]
      have hL2 : L ^ 2 - 2 * L ≥ n ^ 2 - 2 * n := by nlinarith
      nlinarith
    · rw [hc1, hc2, hc3]
      nlinarith
    · rw [hc2, hc3, hc4]
      set x := w2 - L
      set y := L - n
      set A := 2 * n + x + 2 * y
      have hx : 0 ≤ x := by omega
      have hy : 0 ≤ y := by omega
      have hA : 0 < A := by omega
      have hdiff : (-(2 * (w2 + L) - L - n + 1)) ^ 2 -
          (w2 + L + L - n) * (w2 + n) =
          2 * A * (x + y + 1) + (x + y + 1) ^ 2 + y ^ 2 := by
        dsimp only [A, x, y]; ring
      nlinarith
    · rw [hc3, hc4, hc5]
      nlinarith
    · rw [hc4, hc5, hc6]
      nlinarith

end LwwConj47.RankLe3
