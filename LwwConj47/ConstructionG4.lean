module

public import LwwConj47.Defs
public import LwwConj47.Lattice
public import LwwConj47.GrassmannCount3
public import LwwConj47.MRDCode3
public import LwwConj47.ExactPoly

/-!
# Gabidulin MRD-Coalescence Rank-4 Matroid `G_{4, 6, q}`

Direct rank-4 (`r = 4`, ambient dimension `6` over `𝔽_q`) MRD-coalescence construction over
`Ext3 F p × Ext3 F p` (`q⁹` coalesced rank-3 hyperplanes `PG(2, q) + e`):
- `G4_isSimple`
- `G4_rank_eq_four`
- `G4_isThreeConnected`
- `G4_flags_eq_poly` (`6 * c1, c2, c12, c3, c13, c23, c123` exact polynomials in `q`)
-/

@[expose] public section

open scoped BigOperators Classical

namespace LwwConj47.ConstructionG4

open LwwConj47.MRD3
open LwwConj47.Grassmann3
open LwwConj47.ExactPoly
open LwwConj47.FinMatroid

/-! ### 1. Integer Combinatorial Identities -/

private lemma two_mul_choose_two (m : ℕ) : 2 * Nat.choose m 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    cases k with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      calc 2 * (j + 1 + Nat.choose (j + 1) 2)
          = 2 * Nat.choose (j + 1) 2 + 2 * (j + 1) := by ring
        _ = (j + 1) * j + 2 * (j + 1) := by rw [ih]
        _ = (j + 1 + 1) * (j + 1) := by ring

private lemma six_mul_choose_three (m : ℕ) :
    6 * Nat.choose m 3 = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    have h2 := two_mul_choose_two k
    cases k with
    | zero => decide
    | succ j =>
      cases j with
      | zero => decide
      | succ r =>
        have h1 : r + 2 - 1 = r + 1 := rfl
        have h2' : r + 2 - 2 = r := rfl
        have h3 : r + 3 - 1 = r + 2 := rfl
        have h4 : r + 3 - 2 = r + 1 := rfl
        simp only [show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = r + 3 from rfl,
          h1, h2', h3, h4] at h2 ih ⊢
        calc 6 * (Nat.choose (r + 2) 2 + Nat.choose (r + 2) 3)
            = 6 * Nat.choose (r + 2) 3 + 3 * (2 * Nat.choose (r + 2) 2) := by ring
          _ = (r + 2) * (r + 1) * r + 3 * ((r + 2) * (r + 1)) := by rw [ih, h2]
          _ = (r + 3) * (r + 2) * (r + 1) := by ring

private lemma c2_int (m : ℕ) (hm : 1 ≤ m) :
    (6 : ℤ) * (Nat.choose m 2 : ℤ) = 3 * (m : ℤ) * ((m : ℤ) - 1) := by
  have h := congrArg (fun x : ℕ => (x : ℤ)) (two_mul_choose_two m)
  push_cast [hm] at h
  linarith

private lemma c3_int (m : ℕ) (hm : 2 ≤ m) :
    (6 : ℤ) * (Nat.choose m 3 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
  have h := congrArg (fun x : ℕ => (x : ℤ)) (six_mul_choose_three m)
  have hm1 : 1 ≤ m := by omega
  push_cast [hm1, hm] at h
  linarith

/-! ### 2. Ground Set and Rank Function of `G4` -/

section GroundAndRank

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- Ambient `6`-dimensional `F`-vector space `Ext3 × Ext3`. -/
abbrev Ambient := Ext3 F p × Ext3 F p

omit [DecidableEq F] in
lemma finrank_ambient : Module.finrank F (Ambient F p) = 6 := by
  rw [Module.finrank_prod, finrank_ext3 F p]

/-- Lines (`1`-dimensional subspaces) of `Ambient`. -/
abbrev Line := {W : Submodule F (Ambient F p) // Module.finrank F W = 1}

/-- Ground set `PG(5, q) ⊔ Ext3` of size `(q⁶ - 1)/(q - 1) + q³`. -/
abbrev Ground := Sum (Line F p) (Ext3 F p)

noncomputable instance : Fintype (Line F p) := inferInstance
noncomputable instance : DecidableEq (Line F p) := Classical.decEq _
noncomputable instance : Fintype (Ground F p) := inferInstance
noncomputable instance : DecidableEq (Ground F p) := Classical.decEq _

/-- Projective points inside `A`. -/
noncomputable def projPts (A : Finset (Ground F p)) : Finset (Line F p) :=
  Finset.univ.filter (fun L => Sum.inl L ∈ A)

/-- External points inside `A`. -/
noncomputable def extPts (A : Finset (Ground F p)) : Finset (Ext3 F p) :=
  Finset.univ.filter (fun α => Sum.inr α ∈ A)

/-- Subspace of `Ambient` spanned by projective points of `A`. -/
noncomputable def projSpan (A : Finset (Ground F p)) : Submodule F (Ambient F p) :=
  ⨆ L ∈ projPts F p A, L.1

omit [DecidableEq F] in
@[simp] lemma mem_projPts {A : Finset (Ground F p)} {L : Line F p} :
    L ∈ projPts F p A ↔ Sum.inl L ∈ A := by
  simp [projPts]

omit [DecidableEq F] in
@[simp] lemma mem_extPts {A : Finset (Ground F p)} {α : Ext3 F p} :
    α ∈ extPts F p A ↔ Sum.inr α ∈ A := by
  simp [extPts]

lemma projPts_empty : projPts F p ∅ = ∅ := by ext L; simp
lemma extPts_empty : extPts F p ∅ = ∅ := by ext α; simp

lemma projPts_univ : projPts F p Finset.univ = Finset.univ := by ext L; simp
lemma extPts_univ : extPts F p Finset.univ = Finset.univ := by ext α; simp

lemma projPts_mono {A B : Finset (Ground F p)} (h : A ⊆ B) :
    projPts F p A ⊆ projPts F p B := fun _ hL => by
  simp only [mem_projPts] at hL ⊢; exact h hL

lemma extPts_mono {A B : Finset (Ground F p)} (h : A ⊆ B) :
    extPts F p A ⊆ extPts F p B := fun _ hα => by
  simp only [mem_extPts] at hα ⊢; exact h hα

lemma projPts_union (A B : Finset (Ground F p)) :
    projPts F p (A ∪ B) = projPts F p A ∪ projPts F p B := by
  ext L; simp [Finset.mem_union]

lemma projPts_inter (A B : Finset (Ground F p)) :
    projPts F p (A ∩ B) = projPts F p A ∩ projPts F p B := by
  ext L; simp [Finset.mem_inter]

lemma extPts_union (A B : Finset (Ground F p)) :
    extPts F p (A ∪ B) = extPts F p A ∪ extPts F p B := by
  ext α; simp [Finset.mem_union]

lemma extPts_inter (A B : Finset (Ground F p)) :
    extPts F p (A ∩ B) = extPts F p A ∩ extPts F p B := by
  ext α; simp [Finset.mem_inter]

lemma card_ground_eq (A : Finset (Ground F p)) :
    A.card = (projPts F p A).card + (extPts F p A).card := by
  have him : A = (projPts F p A).image Sum.inl ∪ (extPts F p A).image Sum.inr := by
    ext x; cases x <;> simp
  have hdisj : Disjoint ((projPts F p A).image Sum.inl) ((extPts F p A).image Sum.inr) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, not_exists, not_and]
    rintro _ ⟨_, _, rfl⟩ _ _ h
    cases h
  conv_lhs => rw [him]
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

lemma projSpan_empty : projSpan F p ∅ = ⊥ := by
  unfold projSpan
  rw [projPts_empty]
  simp

lemma projSpan_mono {A B : Finset (Ground F p)} (h : A ⊆ B) :
    projSpan F p A ≤ projSpan F p B :=
  iSup₂_mono' fun L hL => ⟨L, projPts_mono F p h hL, le_rfl⟩

lemma projSpan_union (A B : Finset (Ground F p)) :
    projSpan F p (A ∪ B) = projSpan F p A ⊔ projSpan F p B := by
  unfold projSpan
  rw [projPts_union]
  apply le_antisymm
  · refine iSup₂_le fun L hL => ?_
    rw [Finset.mem_union] at hL
    rcases hL with hL | hL
    · exact le_sup_of_le_left (le_iSup_of_le L (le_iSup_of_le hL le_rfl))
    · exact le_sup_of_le_right (le_iSup_of_le L (le_iSup_of_le hL le_rfl))
  · exact sup_le (iSup₂_mono' fun L hL => ⟨L, Finset.mem_union_left _ hL, le_rfl⟩)
      (iSup₂_mono' fun L hL => ⟨L, Finset.mem_union_right _ hL, le_rfl⟩)

lemma projSpan_inter_le (A B : Finset (Ground F p)) :
    projSpan F p (A ∩ B) ≤ projSpan F p A ⊓ projSpan F p B :=
  le_inf (projSpan_mono F p Finset.inter_subset_left)
    (projSpan_mono F p Finset.inter_subset_right)

omit [DecidableEq F] in
private lemma finrank_iSup_lines_le (S : Finset (Line F p)) :
    Module.finrank F ((⨆ L ∈ S, L.1 : Submodule F (Ambient F p))) ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have heq : (⨆ L ∈ insert a s, L.1 : Submodule F (Ambient F p)) =
        a.1 ⊔ (⨆ L ∈ s, L.1 : Submodule F (Ambient F p)) := by
      apply le_antisymm
      · refine iSup₂_le fun L hL => ?_
        rw [Finset.mem_insert] at hL
        rcases hL with rfl | hL
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup_of_le L (le_iSup_of_le hL le_rfl))
      · exact sup_le (le_iSup_of_le a (le_iSup_of_le (Finset.mem_insert_self a s) le_rfl))
          (iSup₂_mono' fun L hL => ⟨L, Finset.mem_insert_of_mem hL, le_rfl⟩)
    rw [heq, Finset.card_insert_of_notMem has]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq a.1
      (⨆ L ∈ s, L.1 : Submodule F (Ambient F p))
    rw [a.2] at hadd
    omega

lemma finrank_projSpan_le_card (A : Finset (Ground F p)) :
    Module.finrank F (projSpan F p A) ≤ (projPts F p A).card :=
  finrank_iSup_lines_le F p (projPts F p A)

omit [DecidableEq F] in
lemma iSup_lines_le_eq (W : Submodule F (Ambient F p)) :
    (⨆ L ∈ Finset.univ.filter (fun L : Line F p => L.1 ≤ W), L.1) = W := by
  apply le_antisymm
  · exact iSup₂_le fun L hL => (Finset.mem_filter.mp hL).2
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact Submodule.zero_mem _
    · let L0 : Submodule F (Ambient F p) := F ∙ x
      have hL0 : Module.finrank F L0 = 1 := finrank_span_singleton hx0
      let L : Line F p := ⟨L0, hL0⟩
      have hmem : L ∈ Finset.univ.filter (fun L : Line F p => L.1 ≤ W) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
      have hxL : x ∈ L.1 := Submodule.subset_span (Set.mem_singleton x)
      have hle : L.1 ≤ (⨆ L ∈ Finset.univ.filter (fun L : Line F p => L.1 ≤ W), L.1) :=
        le_iSup_of_le L (le_iSup_of_le hmem le_rfl)
      exact hle hxL

/-- Unbounded rank sum `dim_F(projSpan A) + |extPts A|`. -/
noncomputable def uRank (A : Finset (Ground F p)) : ℕ :=
  Module.finrank F (projSpan F p A) + (extPts F p A).card

lemma uRank_le_card (A : Finset (Ground F p)) : uRank F p A ≤ A.card := by
  rw [uRank, card_ground_eq F p A]
  exact Nat.add_le_add_right (finrank_projSpan_le_card F p A) _

lemma uRank_mono {A B : Finset (Ground F p)} (h : A ⊆ B) : uRank F p A ≤ uRank F p B :=
  Nat.add_le_add
    (Submodule.finrank_mono (projSpan_mono F p h))
    (Finset.card_le_card (extPts_mono F p h))

lemma uRank_submod (A B : Finset (Ground F p)) :
    uRank F p (A ∪ B) + uRank F p (A ∩ B) ≤ uRank F p A + uRank F p B := by
  unfold uRank
  have h1 : Module.finrank F (projSpan F p (A ∪ B)) + Module.finrank F (projSpan F p (A ∩ B)) ≤
      Module.finrank F (projSpan F p A) + Module.finrank F (projSpan F p B) := by
    rw [projSpan_union, ← Submodule.finrank_sup_add_finrank_inf_eq (projSpan F p A) (projSpan F p B)]
    exact Nat.add_le_add_left (Submodule.finrank_mono (projSpan_inter_le F p A B)) _
  have h2 : (extPts F p (A ∪ B)).card + (extPts F p (A ∩ B)).card =
      (extPts F p A).card + (extPts F p B).card := by
    rw [extPts_union, extPts_inter, Finset.card_union_add_card_inter]
  omega

/-- Truncated ambient matroid rank `min 4 (uRank A)`. -/
noncomputable def rk0 (A : Finset (Ground F p)) : ℕ :=
  min 4 (uRank F p A)

omit [DecidableEq F] in
lemma rk0_le_four (A : Finset (Ground F p)) : rk0 F p A ≤ 4 := min_le_left _ _

lemma rk0_le_card (A : Finset (Ground F p)) : rk0 F p A ≤ A.card :=
  (min_le_right _ _).trans (uRank_le_card F p A)

lemma rk0_mono {A B : Finset (Ground F p)} (h : A ⊆ B) : rk0 F p A ≤ rk0 F p B :=
  min_le_min_left 4 (uRank_mono F p h)

lemma rk0_submod (A B : Finset (Ground F p)) :
    rk0 F p (A ∪ B) + rk0 F p (A ∩ B) ≤ rk0 F p A + rk0 F p B := by
  have hm := uRank_submod F p A B
  have ha := uRank_mono F p (Finset.inter_subset_left : A ∩ B ⊆ A)
  have hb := uRank_mono F p (Finset.inter_subset_right : A ∩ B ⊆ B)
  unfold rk0
  omega

/-- Subset `A` is supported on the coalesced hyperplane `(graphSub L, cosetOf L)`. -/
def IsSpanningGraph (L : Ext3 F p →ₗ[F] Ext3 F p) (A : Finset (Ground F p)) : Prop :=
  projSpan F p A ≤ graphSub F p L ∧ extPts F p A ⊆ {cosetOf F p L}

lemma isSpanningGraph_mono {L : Ext3 F p →ₗ[F] Ext3 F p} {A B : Finset (Ground F p)}
    (hAB : A ⊆ B) (hB : IsSpanningGraph F p L B) : IsSpanningGraph F p L A :=
  ⟨(projSpan_mono F p hAB).trans hB.1, (extPts_mono F p hAB).trans hB.2⟩

lemma isSpanningGraph_union {L : Ext3 F p →ₗ[F] Ext3 F p} {A B : Finset (Ground F p)}
    (hA : IsSpanningGraph F p L A) (hB : IsSpanningGraph F p L B) :
    IsSpanningGraph F p L (A ∪ B) := by
  refine ⟨?_, ?_⟩
  · rw [projSpan_union]
    exact sup_le hA.1 hB.1
  · rw [extPts_union]
    exact Finset.union_subset hA.2 hB.2

/-- A subset is coalesced iff `rk0 A = 4` and it is contained in `H_L` for some `L`. -/
def IsCoalesced (A : Finset (Ground F p)) : Prop :=
  rk0 F p A = 4 ∧ ∃ L : Ext3 F p →ₗ[F] Ext3 F p, IsSpanningGraph F p L A

/-- Exact rank function of `G_{4, 6, q}`. -/
noncomputable def rkG4 (A : Finset (Ground F p)) : ℕ :=
  if IsCoalesced F p A then 3 else rk0 F p A

omit [DecidableEq F] in
lemma rkG4_le_rk0 (A : Finset (Ground F p)) : rkG4 F p A ≤ rk0 F p A := by
  unfold rkG4
  split_ifs with hc
  · rw [hc.1]; decide
  · exact le_rfl

lemma rkG4_le_four (A : Finset (Ground F p)) : rkG4 F p A ≤ 4 :=
  (rkG4_le_rk0 F p A).trans (rk0_le_four F p A)

lemma rkG4_le_card (A : Finset (Ground F p)) : rkG4 F p A ≤ A.card :=
  (rkG4_le_rk0 F p A).trans (rk0_le_card F p A)

lemma rkG4_mono {A B : Finset (Ground F p)} (h : A ⊆ B) : rkG4 F p A ≤ rkG4 F p B := by
  have hr0 := rk0_mono F p h
  unfold rkG4
  split_ifs with hA hB hB
  · exact le_rfl
  · rw [hA.1] at hr0
    have hB4 := rk0_le_four F p B
    omega
  · rcases hB with ⟨hr0B, L, hLB⟩
    have hLA := isSpanningGraph_mono F p h hLB
    have hne : rk0 F p A ≠ 4 := fun h4 => hA ⟨h4, L, hLA⟩
    omega
  · exact hr0

private lemma rk0_inter_le_two_of_ne {A B : Finset (Ground F p)}
    {L₁ L₂ : Ext3 F p →ₗ[F] Ext3 F p} (hne : L₁ ≠ L₂)
    (h1 : IsSpanningGraph F p L₁ A) (h2 : IsSpanningGraph F p L₂ B) :
    rk0 F p (A ∩ B) ≤ 2 := by
  have hproj : projSpan F p (A ∩ B) ≤ graphSub F p L₁ ⊓ graphSub F p L₂ :=
    (projSpan_inter_le F p A B).trans (inf_le_inf h1.1 h2.1)
  have hdim_le : Module.finrank F (projSpan F p (A ∩ B)) ≤
      Module.finrank F (graphSub F p L₁ ⊓ graphSub F p L₂ : Submodule F (Ambient F p)) :=
    Submodule.finrank_mono hproj
  have hext : extPts F p (A ∩ B) ⊆ {cosetOf F p L₁} ∩ {cosetOf F p L₂} := by
    rw [extPts_inter]
    exact Finset.inter_subset_inter h1.2 h2.2
  refine (min_le_right 4 _).trans ?_
  by_cases hcos : cosetOf F p L₁ = cosetOf F p L₂
  · have hdim1 : Module.finrank F (projSpan F p (A ∩ B)) ≤ 1 :=
      hdim_le.trans (finrank_inf_graphSub_le_one F p hne hcos)
    have he1 : (extPts F p (A ∩ B)).card ≤ 1 := by
      have : extPts F p (A ∩ B) ⊆ {cosetOf F p L₁} :=
        hext.trans Finset.inter_subset_left
      exact (Finset.card_le_card this).trans (by simp)
    unfold uRank
    omega
  · have hdim2 : Module.finrank F (projSpan F p (A ∩ B)) ≤ 2 :=
      hdim_le.trans (finrank_inf_graphSub_le_two F p hne)
    have he0 : (extPts F p (A ∩ B)).card = 0 := by
      have hdisj : ({cosetOf F p L₁} : Finset (Ext3 F p)) ∩ {cosetOf F p L₂} = ∅ := by
        ext α
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hα⟩
        exact hcos hα
      rw [hdisj, Finset.subset_empty] at hext
      simp [hext]
    unfold uRank
    omega

private lemma rkG4_submod_coalesced_left {A B : Finset (Ground F p)}
    (hA : IsCoalesced F p A) (hB : ¬ IsCoalesced F p B) :
    rkG4 F p (A ∪ B) + rkG4 F p (A ∩ B) ≤ rkG4 F p A + rkG4 F p B := by
  have hAeq : rkG4 F p A = 3 := by simp [rkG4, hA]
  have hBeq : rkG4 F p B = rk0 F p B := by simp [rkG4, hB]
  rw [hAeq, hBeq]
  by_cases hU : IsCoalesced F p (A ∪ B)
  · have hUeq : rkG4 F p (A ∪ B) = 3 := by simp [rkG4, hU]
    have hI : rkG4 F p (A ∩ B) ≤ rk0 F p B :=
      (rkG4_le_rk0 F p (A ∩ B)).trans (rk0_mono F p Finset.inter_subset_right)
    omega
  · have hU4 : rkG4 F p (A ∪ B) = 4 := by
      have hr0U : rk0 F p (A ∪ B) = 4 := by
        have h1 := rk0_mono F p (Finset.subset_union_left : A ⊆ A ∪ B)
        have h2 := rk0_le_four F p (A ∪ B)
        rw [hA.1] at h1
        omega
      simp [rkG4, hU, hr0U]
    rw [hU4]
    by_cases huB : 4 ≤ uRank F p B
    · have hrB : rk0 F p B = 4 := by unfold rk0; omega
      have hI : rkG4 F p (A ∩ B) ≤ 3 := by
        have := rkG4_mono F p (Finset.inter_subset_left : A ∩ B ⊆ A)
        omega
      omega
    · have hrB : rk0 F p B = uRank F p B := by unfold rk0; omega
      rcases hA with ⟨hr0A, L, hLA⟩
      have hnLB : ¬ IsSpanningGraph F p L B := fun hLB => by
        apply hU
        have hr0U : rk0 F p (A ∪ B) = 4 := by
          have h1 := rk0_mono F p (Finset.subset_union_left : A ⊆ A ∪ B)
          have h2 := rk0_le_four F p (A ∪ B)
          rw [hr0A] at h1
          omega
        exact ⟨hr0U, L, isSpanningGraph_union F p hLA hLB⟩
      have hI_lt : uRank F p (A ∩ B) < uRank F p B := by
        have hIA : IsSpanningGraph F p L (A ∩ B) :=
          isSpanningGraph_mono F p Finset.inter_subset_left hLA
        rw [IsSpanningGraph, not_and] at hnLB
        by_cases hprojB : projSpan F p B ≤ graphSub F p L
        · have hextB := hnLB hprojB
          have hsub : extPts F p (A ∩ B) ⊂ extPts F p B := by
            rw [Finset.ssubset_iff_of_subset (extPts_mono F p Finset.inter_subset_right)]
            rw [Finset.not_subset] at hextB
            rcases hextB with ⟨β, hβB, hβL⟩
            exact ⟨β, hβB, fun hβI => hβL (hIA.2 hβI)⟩
          have hdim : Module.finrank F (projSpan F p (A ∩ B)) ≤ Module.finrank F (projSpan F p B) :=
            Submodule.finrank_mono (projSpan_mono F p Finset.inter_subset_right)
          have hcard := Finset.card_lt_card hsub
          unfold uRank
          omega
        · have hsub : projSpan F p (A ∩ B) < projSpan F p B := by
            refine lt_of_le_of_ne (projSpan_mono F p Finset.inter_subset_right) fun heq => hprojB ?_
            rw [← heq]
            exact hIA.1
          have hdim := Submodule.finrank_lt_finrank_of_lt hsub
          have hcard : (extPts F p (A ∩ B)).card ≤ (extPts F p B).card :=
            Finset.card_le_card (extPts_mono F p Finset.inter_subset_right)
          unfold uRank
          omega
      have hI : rkG4 F p (A ∩ B) ≤ uRank F p (A ∩ B) :=
        (rkG4_le_rk0 F p (A ∩ B)).trans (min_le_right _ _)
      omega

lemma rkG4_submod (A B : Finset (Ground F p)) :
    rkG4 F p (A ∪ B) + rkG4 F p (A ∩ B) ≤ rkG4 F p A + rkG4 F p B := by
  by_cases hA : IsCoalesced F p A <;> by_cases hB : IsCoalesced F p B
  · have hAeq : rkG4 F p A = 3 := by simp [rkG4, hA]
    have hBeq : rkG4 F p B = 3 := by simp [rkG4, hB]
    rw [hAeq, hBeq]
    rcases hA with ⟨hr0A, L₁, hL₁⟩
    rcases hB with ⟨hr0B, L₂, hL₂⟩
    by_cases hL : L₁ = L₂
    · subst hL
      have hU : IsCoalesced F p (A ∪ B) := by
        have hr0U : rk0 F p (A ∪ B) = 4 := by
          have h1 := rk0_mono F p (Finset.subset_union_left : A ⊆ A ∪ B)
          have h2 := rk0_le_four F p (A ∪ B)
          omega
        exact ⟨hr0U, L₁, isSpanningGraph_union F p hL₁ hL₂⟩
      have hUeq : rkG4 F p (A ∪ B) = 3 := by simp [rkG4, hU]
      have hI : rkG4 F p (A ∩ B) ≤ 3 := by
        have := rkG4_mono F p (Finset.inter_subset_left : A ∩ B ⊆ A)
        omega
      omega
    · have hU := rkG4_le_four F p (A ∪ B)
      have hI : rkG4 F p (A ∩ B) ≤ 2 :=
        (rkG4_le_rk0 F p (A ∩ B)).trans (rk0_inter_le_two_of_ne F p hL hL₁ hL₂)
      omega
  · exact rkG4_submod_coalesced_left F p hA hB
  · rw [Finset.union_comm A B, Finset.inter_comm A B, add_comm (rkG4 F p A)]
    exact rkG4_submod_coalesced_left F p hB hA
  · have hAeq : rkG4 F p A = rk0 F p A := by simp [rkG4, hA]
    have hBeq : rkG4 F p B = rk0 F p B := by simp [rkG4, hB]
    rw [hAeq, hBeq]
    exact ((Nat.add_le_add (rkG4_le_rk0 F p (A ∪ B)) (rkG4_le_rk0 F p (A ∩ B)))).trans
      (rk0_submod F p A B)

/-- The Gabidulin MRD-coalescence matroid `G_{4, 6, q}`. -/
noncomputable def G4 : FinMatroid (Ground F p) where
  rk := rkG4 F p
  rk_le_card := rkG4_le_card F p
  rk_mono := fun _A _B h => rkG4_mono F p h
  rk_submod := rkG4_submod F p

/-! ### 3. Simplicity and Rank 4 -/

omit [DecidableEq F] in
private lemma finrank_iSup_lines_eq_of_card_le_two {S : Finset (Line F p)} (hS : S.card ≤ 2) :
    Module.finrank F ((⨆ L ∈ S, L.1 : Submodule F (Ambient F p))) = S.card := by
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0]
    simp
  · obtain ⟨L, rfl⟩ := Finset.card_eq_one.mp h1
    have hs : (⨆ x ∈ ({L} : Finset (Line F p)), x.1 : Submodule F (Ambient F p)) = L.1 := by
      simp
    rw [hs, L.2, Finset.card_singleton]
  · obtain ⟨L₁, L₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
    have heq : (⨆ x ∈ ({L₁, L₂} : Finset (Line F p)), x.1 : Submodule F (Ambient F p)) =
        L₁.1 ⊔ L₂.1 := by
      apply le_antisymm
      · refine iSup₂_le fun x hx => ?_
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact le_sup_left
        · exact le_sup_right
      · exact sup_le
          (le_iSup_of_le L₁ (le_iSup_of_le (Finset.mem_insert_self L₁ _) le_rfl))
          (le_iSup_of_le L₂ (le_iSup_of_le (Finset.mem_insert_of_mem (Finset.mem_singleton_self L₂)) le_rfl))
    have hinf : (L₁.1 ⊓ L₂.1 : Submodule F (Ambient F p)) = ⊥ := by
      by_contra hbot
      have hne0 : ∃ v ∈ (L₁.1 ⊓ L₂.1 : Submodule F (Ambient F p)), v ≠ 0 := by
        by_contra h
        push Not at h
        apply hbot
        ext x
        exact ⟨fun hx => by simp [h x hx], fun hx => by simp at hx; subst hx; exact Submodule.zero_mem _⟩
      obtain ⟨v, hv, hv0⟩ := hne0
      have hpos : 1 ≤ Module.finrank F (L₁.1 ⊓ L₂.1 : Submodule F (Ambient F p)) :=
        (finrank_span_singleton hv0).symm.le.trans
          (Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)))
      have hle1 : Module.finrank F (L₁.1 ⊓ L₂.1 : Submodule F (Ambient F p)) ≤ 1 := by
        simpa [L₁.2] using Submodule.finrank_mono (inf_le_left (a := L₁.1) (b := L₂.1))
      have heq1 : L₁.1 ⊓ L₂.1 = L₁.1 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [L₁.2]; omega)
      have heq2 : L₁.1 ⊓ L₂.1 = L₂.1 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [L₂.2]; omega)
      exact hne (Subtype.ext (heq1.symm.trans heq2))
    rw [heq, Finset.card_pair hne]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq L₁.1 L₂.1
    rw [hinf, finrank_bot, add_zero, L₁.2, L₂.2] at hadd
    exact hadd

lemma G4_isSimple : (G4 F p).IsSimple := by
  intro A hA
  change rkG4 F p A = A.card
  have hp2 : (projPts F p A).card ≤ 2 := by
    rw [card_ground_eq F p A] at hA
    omega
  have hu : uRank F p A = A.card := by
    rw [uRank, projSpan, finrank_iSup_lines_eq_of_card_le_two F p hp2, ← card_ground_eq F p A]
  have hr0 : rk0 F p A = A.card := by
    rw [rk0, hu]
    exact min_eq_right (by omega)
  have hnc : ¬ IsCoalesced F p A := fun hc => by
    rw [hc.1] at hr0
    omega
  simp [rkG4, hnc, hr0]

lemma card_extPts_univ :
    (extPts F p Finset.univ).card = (Fintype.card F) ^ 3 := by
  rw [extPts_univ, Finset.card_univ, card_ext3 F p]

lemma G4_rank_eq_four (hq : 4 ≤ Fintype.card F) : (G4 F p).rank = 4 := by
  change rkG4 F p Finset.univ = 4
  have hcard : 4 ≤ (extPts F p Finset.univ).card := by
    rw [card_extPts_univ F p]
    have h1 : 4 ^ 3 ≤ (Fintype.card F) ^ 3 := Nat.pow_le_pow_left hq 3
    omega
  have hr0 : rk0 F p Finset.univ = 4 := by
    unfold rk0 uRank
    omega
  have hnc : ¬ IsCoalesced F p Finset.univ := fun ⟨_, L, hL⟩ => by
    have h1 := (Finset.card_le_card hL.2).trans (by simp : ({cosetOf F p L} : Finset _).card ≤ 1)
    omega
  simp [rkG4, hnc, hr0]

/-! ### 4. Flat Boxes (`flatBox W B`) and Low-Rank (`rk ≤ 2`) Classification -/

/-- Canonical flat box `flatBox W B := {inl L | L ≤ W} ∪ {inr α | α ∈ B}`. -/
noncomputable def flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext3 F p)) :
    Finset (Ground F p) :=
  Finset.univ.filter (Sum.elim (fun L : Line F p => L.1 ≤ W) (fun α : Ext3 F p => α ∈ B))

omit [DecidableEq F] in
@[simp] lemma mem_flatBox_inl {W : Submodule F (Ambient F p)} {B : Finset (Ext3 F p)}
    {L : Line F p} :
    Sum.inl L ∈ flatBox F p W B ↔ L.1 ≤ W := by
  simp [flatBox]

omit [DecidableEq F] in
@[simp] lemma mem_flatBox_inr {W : Submodule F (Ambient F p)} {B : Finset (Ext3 F p)}
    {α : Ext3 F p} :
    Sum.inr α ∈ flatBox F p W B ↔ α ∈ B := by
  simp [flatBox]

lemma projPts_flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext3 F p)) :
    projPts F p (flatBox F p W B) = Finset.univ.filter (fun L : Line F p => L.1 ≤ W) := by
  ext L; simp

lemma extPts_flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext3 F p)) :
    extPts F p (flatBox F p W B) = B := by
  ext α; simp

lemma projSpan_flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext3 F p)) :
    projSpan F p (flatBox F p W B) = W := by
  unfold projSpan
  rw [projPts_flatBox, iSup_lines_le_eq]

lemma uRank_flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext3 F p)) :
    uRank F p (flatBox F p W B) = Module.finrank F W + B.card := by
  rw [uRank, projSpan_flatBox, extPts_flatBox]

lemma flatBox_inj {W₁ W₂ : Submodule F (Ambient F p)} {B₁ B₂ : Finset (Ext3 F p)} :
    flatBox F p W₁ B₁ = flatBox F p W₂ B₂ ↔ W₁ = W₂ ∧ B₁ = B₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg (projSpan F p) h
      simpa [projSpan_flatBox] using this
    · have := congrArg (extPts F p) h
      simpa [extPts_flatBox] using this
  · rintro ⟨rfl, rfl⟩; rfl

lemma flatBox_subset_iff {W₁ W₂ : Submodule F (Ambient F p)} {B₁ B₂ : Finset (Ext3 F p)} :
    flatBox F p W₁ B₁ ⊆ flatBox F p W₂ B₂ ↔ W₁ ≤ W₂ ∧ B₁ ⊆ B₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := projSpan_mono F p h
      simpa [projSpan_flatBox] using this
    · have := extPts_mono F p h
      simpa [extPts_flatBox] using this
  · rintro ⟨hW, hB⟩ x hx
    cases x with
    | inl L =>
      rw [mem_flatBox_inl] at hx ⊢
      exact hx.trans hW
    | inr α =>
      rw [mem_flatBox_inr] at hx ⊢
      exact hB hx

lemma subset_flatBox_self (A : Finset (Ground F p)) :
    A ⊆ flatBox F p (projSpan F p A) (extPts F p A) := by
  intro x hx
  cases x with
  | inl L =>
    rw [mem_flatBox_inl]
    unfold projSpan
    exact le_iSup_of_le L (le_iSup_of_le ((mem_projPts F p).mpr hx) le_rfl)
  | inr α =>
    rw [mem_flatBox_inr]
    exact (mem_extPts F p).mpr hx

lemma flatBox_bot_empty : flatBox F p ⊥ ∅ = ∅ := by
  ext x
  cases x with
  | inl L =>
    have hL : ¬ L.1 ≤ ⊥ := fun h => by
      have := Submodule.finrank_mono h
      rw [finrank_bot, L.2] at this
      omega
    simp [hL]
  | inr α => simp

lemma rkG4_flatBox_of_le_three {W : Submodule F (Ambient F p)} {B : Finset (Ext3 F p)}
    (h : Module.finrank F W + B.card ≤ 3) :
    rkG4 F p (flatBox F p W B) = Module.finrank F W + B.card := by
  have hu : uRank F p (flatBox F p W B) = Module.finrank F W + B.card := uRank_flatBox F p W B
  have hr0 : rk0 F p (flatBox F p W B) = Module.finrank F W + B.card := by
    rw [rk0, hu]
    exact min_eq_right (by omega)
  have hnc : ¬ IsCoalesced F p (flatBox F p W B) := fun hc => by
    rw [hc.1] at hr0
    omega
  simp [rkG4, hnc, hr0]

private lemma insert_uRank_gt_of_notMem {W : Submodule F (Ambient F p)} {B : Finset (Ext3 F p)}
    {x : Ground F p} (hx : x ∉ flatBox F p W B) :
    uRank F p (insert x (flatBox F p W B)) = Module.finrank F W + B.card + 1 := by
  cases x with
  | inl L =>
    have hnot : ¬ L.1 ≤ W := by simpa using hx
    have hext : extPts F p (insert (Sum.inl L) (flatBox F p W B)) = B := by
      ext α; simp
    have hproj : projSpan F p (insert (Sum.inl L) (flatBox F p W B)) = L.1 ⊔ W := by
      have hsplit : insert (Sum.inl L) (flatBox F p W B) = {Sum.inl L} ∪ flatBox F p W B := rfl
      rw [hsplit, projSpan_union, projSpan_flatBox]
      congr 1
      have hsing : projPts F p ({Sum.inl L} : Finset (Ground F p)) = {L} := by
        ext M; simp
      unfold projSpan
      rw [hsing]
      apply le_antisymm
      · refine iSup₂_le fun M hM => ?_
        rw [Finset.mem_singleton] at hM
        subst hM
        exact le_rfl
      · exact le_iSup_of_le L (le_iSup_of_le (Finset.mem_singleton_self L) le_rfl)
    have hinf : (L.1 ⊓ W : Submodule F (Ambient F p)) = ⊥ := by
      by_contra hbot
      have hne0 : ∃ v ∈ (L.1 ⊓ W : Submodule F (Ambient F p)), v ≠ 0 := by
        by_contra h
        push Not at h
        apply hbot
        ext x
        exact ⟨fun hx => by simp [h x hx], fun hx => by simp at hx; subst hx; exact Submodule.zero_mem _⟩
      obtain ⟨v, hv, hv0⟩ := hne0
      have hpos : 1 ≤ Module.finrank F (L.1 ⊓ W : Submodule F (Ambient F p)) :=
        (finrank_span_singleton hv0).symm.le.trans
          (Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)))
      have hle1 : Module.finrank F (L.1 ⊓ W : Submodule F (Ambient F p)) ≤ 1 := by
        simpa [L.2] using Submodule.finrank_mono (inf_le_left (a := L.1) (b := W))
      have heq1 : L.1 ⊓ W = L.1 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [L.2]; omega)
      exact hnot (heq1 ▸ inf_le_right)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq L.1 W
    rw [hinf, finrank_bot, add_zero, L.2] at hadd
    rw [uRank, hproj, hext, hadd]
    omega
  | inr α =>
    have hnot : α ∉ B := by simpa using hx
    have hproj : projSpan F p (insert (Sum.inr α) (flatBox F p W B)) = W := by
      have hsplit : insert (Sum.inr α) (flatBox F p W B) = {Sum.inr α} ∪ flatBox F p W B := rfl
      rw [hsplit, projSpan_union, projSpan_flatBox]
      have hbot : projSpan F p ({Sum.inr α} : Finset (Ground F p)) = ⊥ := by
        unfold projSpan
        have he : projPts F p ({Sum.inr α} : Finset (Ground F p)) = ∅ := by ext M; simp
        rw [he]; simp
      rw [hbot, bot_sup_eq]
    have hext : extPts F p (insert (Sum.inr α) (flatBox F p W B)) = insert α B := by
      ext β; simp
    rw [uRank, hproj, hext, Finset.card_insert_of_notMem hnot]
    omega

lemma isFlat_flatBox_of_le_two {W : Submodule F (Ambient F p)} {B : Finset (Ext3 F p)}
    (h : Module.finrank F W + B.card ≤ 2) :
    (G4 F p).IsFlat (flatBox F p W B) := by
  intro x hx
  change rkG4 F p (flatBox F p W B) < rkG4 F p (insert x (flatBox F p W B))
  rw [rkG4_flatBox_of_le_three F p (by omega)]
  have hu := insert_uRank_gt_of_notMem F p hx
  have hr0 : rk0 F p (insert x (flatBox F p W B)) = Module.finrank F W + B.card + 1 := by
    rw [rk0, hu]
    exact min_eq_right (by omega)
  have hnc : ¬ IsCoalesced F p (insert x (flatBox F p W B)) := fun hc => by
    rw [hc.1] at hr0
    omega
  simp [rkG4, hnc, hr0]

lemma eq_flatBox_of_isFlat_rk_le_two {H : Finset (Ground F p)}
    (hflat : (G4 F p).IsFlat H) (hrk : (G4 F p).rk H ≤ 2) :
    ∃ W : Submodule F (Ambient F p), ∃ B : Finset (Ext3 F p),
      Module.finrank F W + B.card = (G4 F p).rk H ∧ H = flatBox F p W B := by
  change rkG4 F p H ≤ 2 at hrk
  have hr0 : rk0 F p H ≤ 2 := by
    by_cases hc : IsCoalesced F p H
    · simp [rkG4, hc] at hrk
    · simpa [rkG4, hc] using hrk
  have hu : uRank F p H = rkG4 F p H := by
    have hu_le : uRank F p H ≤ 2 := by unfold rk0 at hr0; omega
    have hr0_eq : rk0 F p H = uRank F p H := by unfold rk0; omega
    have hnc : ¬ IsCoalesced F p H := fun hc => by rw [hc.1] at hr0_eq; omega
    simp [rkG4, hnc, hr0_eq]
  refine ⟨projSpan F p H, extPts F p H, hu, ?_⟩
  refine (G4 F p).eq_of_subset_of_rk_eq hflat (subset_flatBox_self F p H) ?_
  change rkG4 F p H = rkG4 F p (flatBox F p (projSpan F p H) (extPts F p H))
  rw [rkG4_flatBox_of_le_three F p (by change uRank F p H ≤ 3; omega)]
  exact hu.symm

lemma slice_flatBox_of_le_two (W : Submodule F (Ambient F p)) (B : Finset (Ext3 F p))
    {k : ℕ} (hk : k ≤ 2) :
    ∀ H' : Finset (Ground F p),
      H' ∈ (G4 F p).slice ∅ (flatBox F p W B) k ↔
        ∃ W' : Submodule F (Ambient F p), ∃ B' : Finset (Ext3 F p),
          W' ≤ W ∧ B' ⊆ B ∧ Module.finrank F W' + B'.card = k ∧ H' = flatBox F p W' B' := by
  intro H'
  rw [FinMatroid.mem_slice_iff, (G4 F p).rk_empty, zero_add]
  constructor
  · rintro ⟨hflat, _, hsub, hrk⟩
    obtain ⟨W', B', hdim, rfl⟩ := eq_flatBox_of_isFlat_rk_le_two F p hflat (by omega)
    rw [flatBox_subset_iff] at hsub
    exact ⟨W', B', hsub.1, hsub.2, hdim.trans hrk, rfl⟩
  · rintro ⟨W', B', hW', hB', hdim, rfl⟩
    refine ⟨isFlat_flatBox_of_le_two F p (by omega), Finset.empty_subset _,
      (flatBox_subset_iff F p).mpr ⟨hW', hB'⟩, ?_⟩
    change rkG4 F p (flatBox F p W' B') = k
    rw [rkG4_flatBox_of_le_three F p (by omega), hdim]

/-! ### 5. Rank-3 Hyperplane Classification (`coalescedFlat` vs Non-Coalesced `flatBox`) -/

/-- The `q⁹` coalesced hyperplanes `H_L = flatBox (graphSub L) {cosetOf L}`. -/
noncomputable def coalescedFlat (L : Ext3 F p →ₗ[F] Ext3 F p) : Finset (Ground F p) :=
  flatBox F p (graphSub F p L) {cosetOf F p L}

lemma rk0_coalescedFlat (L : Ext3 F p →ₗ[F] Ext3 F p) :
    rk0 F p (coalescedFlat F p L) = 4 := by
  unfold rk0 coalescedFlat
  rw [uRank_flatBox, finrank_graphSub, Finset.card_singleton]
  decide

lemma isCoalesced_coalescedFlat (L : Ext3 F p →ₗ[F] Ext3 F p) :
    IsCoalesced F p (coalescedFlat F p L) :=
  ⟨rk0_coalescedFlat F p L, L, by
    rw [IsSpanningGraph, coalescedFlat, projSpan_flatBox, extPts_flatBox]
    exact ⟨le_rfl, Finset.Subset.rfl⟩⟩

lemma rkG4_coalescedFlat (L : Ext3 F p →ₗ[F] Ext3 F p) :
    (G4 F p).rk (coalescedFlat F p L) = 3 := by
  change rkG4 F p (coalescedFlat F p L) = 3
  simp [rkG4, isCoalesced_coalescedFlat]

lemma isFlat_coalescedFlat (L : Ext3 F p →ₗ[F] Ext3 F p) :
    (G4 F p).IsFlat (coalescedFlat F p L) := by
  intro x hx
  change rkG4 F p (coalescedFlat F p L) < rkG4 F p (insert x (coalescedFlat F p L))
  rw [show rkG4 F p (coalescedFlat F p L) = 3 from rkG4_coalescedFlat F p L]
  have hr0 : rk0 F p (insert x (coalescedFlat F p L)) = 4 := by
    have h1 := rk0_mono F p (Finset.subset_insert x (coalescedFlat F p L))
    have h2 := rk0_le_four F p (insert x (coalescedFlat F p L))
    rw [rk0_coalescedFlat] at h1
    omega
  have hnc : ¬ IsCoalesced F p (insert x (coalescedFlat F p L)) := fun ⟨_, L', hL'⟩ => by
    have hsub := isSpanningGraph_mono F p (Finset.subset_insert x (coalescedFlat F p L)) hL'
    by_cases heq : L' = L
    · subst heq
      apply hx
      cases x with
      | inl M =>
        have hM : M.1 ≤ projSpan F p (insert (Sum.inl M) (coalescedFlat F p L')) := by
          unfold projSpan
          exact le_iSup_of_le M (le_iSup_of_le ((mem_projPts F p).mpr (Finset.mem_insert_self _ _)) le_rfl)
        rw [coalescedFlat, mem_flatBox_inl]
        exact hM.trans hL'.1
      | inr α =>
        have hα : α ∈ extPts F p (insert (Sum.inr α) (coalescedFlat F p L')) :=
          (mem_extPts F p).mpr (Finset.mem_insert_self _ _)
        rw [coalescedFlat, mem_flatBox_inr]
        exact hL'.2 hα
    · have h3 : graphSub F p L ≤ graphSub F p L' := by
        simpa [coalescedFlat, projSpan_flatBox] using hsub.1
      have hdim : 3 ≤ Module.finrank F (graphSub F p L ⊓ graphSub F p L' : Submodule F (Ambient F p)) :=
        (finrank_graphSub F p L).symm.le.trans (Submodule.finrank_mono (le_inf le_rfl h3))
      have h2 := finrank_inf_graphSub_le_two F p (Ne.symm heq)
      exact absurd (hdim.trans h2) (by decide)
  simp [rkG4, hnc, hr0]

lemma coalescedFlat_injective : Function.Injective (coalescedFlat F p) := by
  intro L₁ L₂ h
  have hg := (flatBox_inj F p).mp h
  exact graphSub_injective F p hg.1

lemma isFlat_flatBox_rk3_iff {W : Submodule F (Ambient F p)} {B : Finset (Ext3 F p)}
    (hdim : Module.finrank F W + B.card = 3) :
    (G4 F p).IsFlat (flatBox F p W B) ↔
      ¬ ∃ L : Ext3 F p →ₗ[F] Ext3 F p, W ≤ graphSub F p L ∧ B ⊆ {cosetOf F p L} := by
  constructor
  · intro hflat ⟨L, hWL, hBL⟩
    have hsub : flatBox F p W B ⊆ coalescedFlat F p L :=
      (flatBox_subset_iff F p).mpr ⟨hWL, hBL⟩
    have hne : flatBox F p W B ≠ coalescedFlat F p L := fun heq => by
      have hu := congrArg (uRank F p) heq
      rw [uRank_flatBox, coalescedFlat, uRank_flatBox, finrank_graphSub, Finset.card_singleton] at hu
      omega
    have hss : flatBox F p W B ⊂ coalescedFlat F p L :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hlt := (G4 F p).rk_lt_of_ssubset hflat hss
    have hr1 : (G4 F p).rk (flatBox F p W B) = 3 := by
      change rkG4 F p (flatBox F p W B) = 3
      exact (rkG4_flatBox_of_le_three F p (by omega)).trans hdim
    rw [hr1, rkG4_coalescedFlat] at hlt
    omega
  · intro hno x hx
    change rkG4 F p (flatBox F p W B) < rkG4 F p (insert x (flatBox F p W B))
    rw [rkG4_flatBox_of_le_three F p (by omega), hdim]
    have hu := insert_uRank_gt_of_notMem F p hx
    have hr0 : rk0 F p (insert x (flatBox F p W B)) = 4 := by
      rw [rk0, hu, hdim]
      decide
    have hnc : ¬ IsCoalesced F p (insert x (flatBox F p W B)) := fun ⟨_, L, hL⟩ => by
      have hsub := isSpanningGraph_mono F p (Finset.subset_insert x (flatBox F p W B)) hL
      rw [IsSpanningGraph, projSpan_flatBox, extPts_flatBox] at hsub
      exact hno ⟨L, hsub⟩
    simp [rkG4, hnc, hr0]

lemma slice3_mem_iff {H : Finset (Ground F p)} :
    H ∈ (G4 F p).slice ∅ Finset.univ 3 ↔
      (∃ L : Ext3 F p →ₗ[F] Ext3 F p, H = coalescedFlat F p L) ∨
      (∃ W : Submodule F (Ambient F p), ∃ B : Finset (Ext3 F p),
        Module.finrank F W + B.card = 3 ∧
        (¬ ∃ L : Ext3 F p →ₗ[F] Ext3 F p, W ≤ graphSub F p L ∧ B ⊆ {cosetOf F p L}) ∧
        H = flatBox F p W B) := by
  rw [FinMatroid.mem_slice_iff, (G4 F p).rk_empty, zero_add]
  constructor
  · rintro ⟨hflat, _, _, hrk⟩
    by_cases hc : IsCoalesced F p H
    · left
      rcases hc with ⟨_, L, hL⟩
      refine ⟨L, (G4 F p).eq_of_subset_of_rk_eq hflat ?_ ?_⟩
      · refine (subset_flatBox_self F p H).trans ((flatBox_subset_iff F p).mpr hL)
      · rw [hrk, rkG4_coalescedFlat]
    · right
      change rkG4 F p H = 3 at hrk
      have hr0 : rk0 F p H = 3 := by simpa [rkG4, hc] using hrk
      have hu : uRank F p H = 3 := by unfold rk0 at hr0; omega
      refine ⟨projSpan F p H, extPts F p H, hu, ?_, ?_⟩
      · intro ⟨L, hWL, hBL⟩
        have hsub : H ⊆ coalescedFlat F p L :=
          (subset_flatBox_self F p H).trans ((flatBox_subset_iff F p).mpr ⟨hWL, hBL⟩)
        have hss : H ⊂ coalescedFlat F p L := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, fun heq => ?_⟩
          have hu' := congrArg (uRank F p) heq
          rw [coalescedFlat, uRank_flatBox, finrank_graphSub, Finset.card_singleton] at hu'
          omega
        have hlt := (G4 F p).rk_lt_of_ssubset hflat hss
        change rkG4 F p H < _ at hlt
        rw [hrk, rkG4_coalescedFlat] at hlt
        omega
      · refine (G4 F p).eq_of_subset_of_rk_eq hflat (subset_flatBox_self F p H) ?_
        change rkG4 F p H = rkG4 F p (flatBox F p (projSpan F p H) (extPts F p H))
        rw [rkG4_flatBox_of_le_three F p (by change uRank F p H ≤ 3; omega)]
        change rkG4 F p H = uRank F p H
        rw [hu]
        exact hrk
  · rintro (⟨L, rfl⟩ | ⟨W, B, hdim, hno, rfl⟩)
    · exact ⟨isFlat_coalescedFlat F p L, Finset.empty_subset _, Finset.subset_univ _,
        rkG4_coalescedFlat F p L⟩
    · refine ⟨(isFlat_flatBox_rk3_iff F p hdim).mpr hno, Finset.empty_subset _, Finset.subset_univ _, ?_⟩
      change rkG4 F p (flatBox F p W B) = 3
      rw [rkG4_flatBox_of_le_three F p (by omega), hdim]

/-! ### 6. Local Sub-Slice Cardinalities Inside Any `flatBox W B` (`k ≤ 2`) -/

omit [DecidableEq F] in
private lemma card_subspace_lt_zero {W : Submodule F (Ambient F p)} {k : ℕ}
    (hlt : Module.finrank F W < k) :
    Fintype.card {W' : Submodule F W // Module.finrank F W' = k} = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨W', hW'⟩ => ?_⟩
  have hle : Module.finrank F W' ≤ Module.finrank F W := by
    rw [← Submodule.finrank_map_subtype_eq W W']
    exact Submodule.finrank_mono (Submodule.map_subtype_le W W')
  omega

omit [DecidableEq F] in
private lemma card_subspace_dim_self {W : Submodule F (Ambient F p)} {d : ℕ}
    (hd : Module.finrank F W = d) :
    Fintype.card {W' : Submodule F W // Module.finrank F W' = d} = 1 := by
  rw [Fintype.card_eq_one_iff_nonempty_unique]
  exact ⟨{
    default := ⟨⊤, by simpa using hd⟩
    uniq := fun ⟨W', hW'⟩ => Subtype.ext (Submodule.eq_of_le_of_finrank_eq le_top (by simpa [hd] using hW'))
  }⟩

private lemma slice1_card_flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext3 F p)) :
    ((G4 F p).slice ∅ (flatBox F p W B) 1).card =
      Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} + B.card := by
  have heq : (G4 F p).slice ∅ (flatBox F p W B) 1 =
      (Finset.univ.image (fun W' : {W' : Submodule F W // Module.finrank F W' = 1} =>
        flatBox F p (W'.1.map W.subtype) ∅)) ∪
      ((B.powersetCard 1).image (fun B' => flatBox F p ⊥ B')) := by
    ext H'
    rw [slice_flatBox_of_le_two F p W B (by omega), Finset.mem_union,
      Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨W', B', hW', hB', hdim, rfl⟩
      have h01 : B'.card = 0 ∨ B'.card = 1 := by omega
      rcases h01 with hB0 | hB1
      · left
        rw [Finset.card_eq_zero.mp hB0]
        refine ⟨⟨W'.comap W.subtype, ?_⟩, ?_, ?_⟩
        · have hmap : (W'.comap W.subtype).map W.subtype = W' :=
            Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW')
          rw [← Submodule.finrank_map_subtype_eq W (W'.comap W.subtype), hmap]; omega
        · simp
        · exact (flatBox_inj F p).mpr ⟨Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW'), rfl⟩
      · right
        have hW0 : W' = ⊥ :=
          (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot]; omega)).symm
        subst hW0
        exact ⟨B', Finset.mem_powersetCard.mpr ⟨hB', hB1⟩, rfl⟩
    · rintro (⟨⟨W', hW'⟩, _, rfl⟩ | ⟨B', hB', rfl⟩)
      · exact ⟨W'.map W.subtype, ∅, Submodule.map_subtype_le W W', Finset.empty_subset B,
          by rw [Submodule.finrank_map_subtype_eq, hW', Finset.card_empty], rfl⟩
      · obtain ⟨hsub, hc1⟩ := Finset.mem_powersetCard.mp hB'
        exact ⟨⊥, B', bot_le, hsub, by rw [finrank_bot, hc1, zero_add], rfl⟩
  have hdisj : Disjoint
      (Finset.univ.image (fun W' : {W' : Submodule F W // Module.finrank F W' = 1} =>
        flatBox F p (W'.1.map W.subtype) ∅))
      ((B.powersetCard 1).image (fun B' => flatBox F p ⊥ B')) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      not_exists, not_and]
    rintro _ ⟨⟨W', hW'⟩, rfl⟩ B' ⟨_, hB1⟩ heq'
    have hh := ((flatBox_inj F p).mp heq').2
    rw [hh] at hB1
    simp at hB1
  have hinj1 : Function.Injective (fun W' : {W' : Submodule F W // Module.finrank F W' = 1} =>
      flatBox F p (W'.1.map W.subtype) ∅) := fun ⟨W₁, _⟩ ⟨W₂, _⟩ h => by
    have hm := ((flatBox_inj F p).mp h).1
    exact Subtype.ext (Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective hm)
  have hinj2 : Function.Injective (fun B' : Finset (Ext3 F p) => flatBox F p ⊥ B') :=
    fun _ _ h => ((flatBox_inj F p).mp h).2
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_univ, Finset.card_powersetCard, Nat.choose_one_right]

private lemma slice2_card_flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext3 F p)) :
    ((G4 F p).slice ∅ (flatBox F p W B) 2).card =
      Fintype.card {W' : Submodule F W // Module.finrank F W' = 2} +
      Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} * B.card +
      Nat.choose B.card 2 := by
  let S20 := Finset.univ.image (fun W' : {W' : Submodule F W // Module.finrank F W' = 2} =>
    flatBox F p (W'.1.map W.subtype) ∅)
  let S11 := (Finset.univ ×ˢ B.powersetCard 1).image
    (fun q : {W' : Submodule F W // Module.finrank F W' = 1} × Finset (Ext3 F p) =>
      flatBox F p (q.1.1.map W.subtype) q.2)
  let S02 := (B.powersetCard 2).image (fun B' => flatBox F p ⊥ B')
  have heq : (G4 F p).slice ∅ (flatBox F p W B) 2 = S20 ∪ S11 ∪ S02 := by
    ext H'
    rw [slice_flatBox_of_le_two F p W B (by omega)]
    simp only [Finset.mem_union, S20, S11, S02, Finset.mem_image, Finset.mem_univ,
      Finset.mem_product, Finset.mem_powersetCard, true_and]
    constructor
    · rintro ⟨W', B', hW', hB', hdim, rfl⟩
      have h012 : B'.card = 0 ∨ B'.card = 1 ∨ B'.card = 2 := by omega
      rcases h012 with hB0 | hB1 | hB2
      · left; left
        rw [Finset.card_eq_zero.mp hB0]
        have hmap : (W'.comap W.subtype).map W.subtype = W' :=
          Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW')
        refine ⟨⟨W'.comap W.subtype, ?_⟩, ?_⟩
        · rw [← Submodule.finrank_map_subtype_eq W, hmap]; omega
        · exact (flatBox_inj F p).mpr ⟨hmap, rfl⟩
      · left; right
        have hmap : (W'.comap W.subtype).map W.subtype = W' :=
          Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW')
        refine ⟨⟨⟨W'.comap W.subtype, ?_⟩, B'⟩, ⟨hB', hB1⟩, ?_⟩
        · rw [← Submodule.finrank_map_subtype_eq W, hmap]; omega
        · exact (flatBox_inj F p).mpr ⟨hmap, rfl⟩
      · right
        have hW0 : W' = ⊥ :=
          (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot]; omega)).symm
        subst hW0
        exact ⟨B', ⟨hB', hB2⟩, rfl⟩
    · rintro ((⟨⟨W', hW'⟩, rfl⟩ | ⟨⟨⟨W', hW'⟩, B'⟩, ⟨hB', hB1⟩, rfl⟩) | ⟨B', ⟨hB', hB2⟩, rfl⟩)
      · exact ⟨W'.map W.subtype, ∅, Submodule.map_subtype_le W W', Finset.empty_subset B,
          by rw [Submodule.finrank_map_subtype_eq, hW', Finset.card_empty], rfl⟩
      · exact ⟨W'.map W.subtype, B', Submodule.map_subtype_le W W', hB',
          by rw [Submodule.finrank_map_subtype_eq, hW', hB1], rfl⟩
      · exact ⟨⊥, B', bot_le, hB', by rw [finrank_bot, hB2, zero_add], rfl⟩
  have hd20_11 : Disjoint S20 S11 := by
    rw [Finset.disjoint_left]
    simp only [S20, S11, Finset.mem_image, Finset.mem_univ, Finset.mem_product,
      Finset.mem_powersetCard, true_and, not_exists, not_and]
    rintro _ ⟨_, rfl⟩ ⟨_, B'⟩ ⟨_, hB1⟩ heq'
    have hh := ((flatBox_inj F p).mp heq').2
    rw [hh] at hB1; simp at hB1
  have hd_02 : Disjoint (S20 ∪ S11) S02 := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_union, S20, S11, S02, Finset.mem_image, Finset.mem_univ,
      Finset.mem_product, Finset.mem_powersetCard, true_and, not_exists, not_and]
    rintro _ (⟨⟨W', hW'⟩, rfl⟩ | ⟨⟨⟨W', hW'⟩, B'⟩, ⟨_, hB1⟩, rfl⟩) B'' ⟨_, hB2⟩ heq'
    · have hh := ((flatBox_inj F p).mp heq').1
      have := congrArg (fun U : Submodule F (Ambient F p) => Module.finrank F U) hh
      rw [Submodule.finrank_map_subtype_eq, hW', finrank_bot] at this
      omega
    · have hh := ((flatBox_inj F p).mp heq').2
      rw [← hh] at hB1; omega
  have hinj20 : Function.Injective (fun W' : {W' : Submodule F W // Module.finrank F W' = 2} =>
      flatBox F p (W'.1.map W.subtype) ∅) := fun ⟨W₁, _⟩ ⟨W₂, _⟩ h => by
    exact Subtype.ext (Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective
      ((flatBox_inj F p).mp h).1)
  have hinj11 : Function.Injective (fun q : {W' : Submodule F W // Module.finrank F W' = 1} × Finset (Ext3 F p) =>
      flatBox F p (q.1.1.map W.subtype) q.2) := fun ⟨⟨W₁, _⟩, B₁⟩ ⟨⟨W₂, _⟩, B₂⟩ h => by
    have hh := (flatBox_inj F p).mp h
    exact Prod.ext
      (Subtype.ext (Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective hh.1))
      hh.2
  have hinj02 : Function.Injective (fun B' : Finset (Ext3 F p) => flatBox F p ⊥ B') :=
    fun _ _ h => ((flatBox_inj F p).mp h).2
  rw [heq, Finset.card_union_of_disjoint hd_02, Finset.card_union_of_disjoint hd20_11,
    Finset.card_image_of_injective _ hinj20, Finset.card_image_of_injective _ hinj11,
    Finset.card_image_of_injective _ hinj02, Finset.card_univ, Finset.card_product,
    Finset.card_univ, Finset.card_powersetCard, Finset.card_powersetCard, Nat.choose_one_right]

private lemma local_c1_flatBox {W : Submodule F (Ambient F p)} {B : Finset (Ext3 F p)} :
    (G4 F p).c1 ∅ (flatBox F p W B) =
      ((Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} : ℕ) : ℤ) + B.card := by
  rw [FinMatroid.c1, slice1_card_flatBox F p W B]
  push_cast; rfl

private lemma local_rk2_flags {W : Submodule F (Ambient F p)} {B : Finset (Ext3 F p)}
    (h2 : Module.finrank F W + B.card = 2) :
    (Module.finrank F W = 2 → (G4 F p).c1 ∅ (flatBox F p W B) = t1 (Fintype.card F)) ∧
    (Module.finrank F W ≤ 1 → (G4 F p).c1 ∅ (flatBox F p W B) = 2) := by
  constructor
  · intro hW2
    rw [local_c1_flatBox F p, card_gr_2_1 F hW2]
    have hB0 : B.card = 0 := by omega
    rw [hB0]; simp
  · intro hW1
    rw [local_c1_flatBox F p]
    have h01 : Module.finrank F W = 0 ∨ Module.finrank F W = 1 := by omega
    rcases h01 with h0 | h1
    · rw [card_subspace_lt_zero F p (by omega : Module.finrank F W < 1)]
      have hB2 : B.card = 2 := by omega
      rw [hB2]; norm_num
    · rw [card_subspace_dim_self F p h1]
      have hB1 : B.card = 1 := by omega
      rw [hB1]; norm_num

private lemma local_c1_c2_c12_flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext3 F p)) :
    (G4 F p).c1 ∅ (flatBox F p W B) =
      ((Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} : ℕ) : ℤ) + B.card ∧
    (G4 F p).c2 ∅ (flatBox F p W B) =
      ((Fintype.card {W' : Submodule F W // Module.finrank F W' = 2} : ℕ) : ℤ) +
      ((Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} : ℕ) : ℤ) * B.card +
      (Nat.choose B.card 2 : ℤ) ∧
    (G4 F p).c12 ∅ (flatBox F p W B) =
      ((Fintype.card {W' : Submodule F W // Module.finrank F W' = 2} : ℕ) : ℤ) * t1 (Fintype.card F) +
      2 * (((Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} : ℕ) : ℤ) * B.card +
        (Nat.choose B.card 2 : ℤ)) := by
  have hc1 := local_c1_flatBox F p (W := W) (B := B)
  have hc2 : (G4 F p).c2 ∅ (flatBox F p W B) =
      ((Fintype.card {W' : Submodule F W // Module.finrank F W' = 2} : ℕ) : ℤ) +
      ((Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} : ℕ) : ℤ) * B.card +
      (Nat.choose B.card 2 : ℤ) := by
    rw [FinMatroid.c2, slice2_card_flatBox F p W B]
    push_cast; ring
  have hc12 : (G4 F p).c12 ∅ (flatBox F p W B) =
      ((Fintype.card {W' : Submodule F W // Module.finrank F W' = 2} : ℕ) : ℤ) * t1 (Fintype.card F) +
      2 * (((Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} : ℕ) : ℤ) * B.card +
        (Nat.choose B.card 2 : ℤ)) := by
    rw [FinMatroid.c12]
    have hpart := slice2_card_flatBox F p W B
    let A20 := (G4 F p).slice ∅ (flatBox F p W B) 2 |>.filter (fun H₂ => (extPts F p H₂).card = 0)
    let A12 := (G4 F p).slice ∅ (flatBox F p W B) 2 |>.filter (fun H₂ => (extPts F p H₂).card ≠ 0)
    have hdisj : Disjoint A20 A12 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [A20, A12, Finset.mem_filter] at hx1 hx2
      exact hx2.2 hx1.2
    have hunion : (G4 F p).slice ∅ (flatBox F p W B) 2 = A20 ∪ A12 := by
      ext x
      simp only [A20, A12, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by
        by_cases he : (extPts F p x).card = 0
        · exact Or.inl ⟨h, he⟩
        · exact Or.inr ⟨h, he⟩,
        fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
    have hA20_card : A20.card = Fintype.card {W' : Submodule F W // Module.finrank F W' = 2} := by
      have hbi : A20 = Finset.univ.image (fun W' : {W' : Submodule F W // Module.finrank F W' = 2} =>
          flatBox F p (W'.1.map W.subtype) ∅) := by
        ext H'
        simp only [A20, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          slice_flatBox_of_le_two F p W B (k := 2) (by decide)]
        constructor
        · rintro ⟨⟨W', B', hW', hB', hdim2, rfl⟩, hB0⟩
          rw [extPts_flatBox, Finset.card_eq_zero] at hB0
          subst hB0
          have hmap : (W'.comap W.subtype).map W.subtype = W' :=
            Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW')
          exact ⟨⟨W'.comap W.subtype,
            by rw [← Submodule.finrank_map_subtype_eq W, hmap]; rw [Finset.card_empty, add_zero] at hdim2; exact hdim2⟩,
            (flatBox_inj F p).mpr ⟨hmap, rfl⟩⟩
        · rintro ⟨⟨W', hW'⟩, rfl⟩
          refine ⟨⟨W'.map W.subtype, ∅, Submodule.map_subtype_le W W', Finset.empty_subset B,
            by rw [Submodule.finrank_map_subtype_eq, hW', Finset.card_empty], rfl⟩, ?_⟩
          simp [extPts_flatBox]
      rw [hbi, Finset.card_image_of_injective _ (fun ⟨W₁, _⟩ ⟨W₂, _⟩ h =>
        Subtype.ext (Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective
          ((flatBox_inj F p).mp h).1)), Finset.card_univ]
    have hA12_card : A12.card =
        Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} * B.card + Nat.choose B.card 2 := by
      have hcard_u := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, hpart, hA20_card] at hcard_u
      omega
    have hsum20 : ∑ H₂ ∈ A20, (G4 F p).c1 ∅ H₂ = (A20.card : ℤ) * t1 (Fintype.card F) := by
      calc ∑ H₂ ∈ A20, (G4 F p).c1 ∅ H₂ = ∑ _H₂ ∈ A20, t1 (Fintype.card F) := by
            refine Finset.sum_congr rfl fun H₂ hH₂ => ?_
            simp only [A20, Finset.mem_filter,
              slice_flatBox_of_le_two F p W B (k := 2) (by decide)] at hH₂
            rcases hH₂ with ⟨⟨W₂, B₂, _, _, hdim2, rfl⟩, hB0⟩
            rw [extPts_flatBox] at hB0
            exact (local_rk2_flags F p hdim2).1 (by omega)
        _ = (A20.card : ℤ) * t1 (Fintype.card F) := by simp [Finset.sum_const]
    have hsum12 : ∑ H₂ ∈ A12, (G4 F p).c1 ∅ H₂ = (A12.card : ℤ) * 2 := by
      calc ∑ H₂ ∈ A12, (G4 F p).c1 ∅ H₂ = ∑ _H₂ ∈ A12, (2 : ℤ) := by
            refine Finset.sum_congr rfl fun H₂ hH₂ => ?_
            simp only [A12, Finset.mem_filter,
              slice_flatBox_of_le_two F p W B (k := 2) (by decide)] at hH₂
            rcases hH₂ with ⟨⟨W₂, B₂, _, _, hdim2, rfl⟩, hBne⟩
            rw [extPts_flatBox] at hBne
            have hBpos : B₂.card ≥ 1 := Nat.pos_of_ne_zero hBne
            exact (local_rk2_flags F p hdim2).2 (by omega)
        _ = (A12.card : ℤ) * 2 := by simp [Finset.sum_const]
    rw [hunion, Finset.sum_union hdisj, hsum20, hsum12, hA20_card, hA12_card]
    push_cast; ring
  exact ⟨hc1, hc2, hc12⟩

/-! ### 7. Ambient `G4` Low Flag Counts (`c1, c2, c12`) -/

theorem G4_low_flags (hq : 4 ≤ Fintype.card F) :
    6 * (G4 F p).c1 ∅ Finset.univ = f1_6 (Fintype.card F) ∧
    6 * (G4 F p).c2 ∅ Finset.univ = f2_6 (Fintype.card F) ∧
    6 * (G4 F p).c12 ∅ Finset.univ = f12_6 (Fintype.card F) := by
  have huniv : (Finset.univ : Finset (Ground F p)) =
      flatBox F p (⊤ : Submodule F (Ambient F p)) (Finset.univ : Finset (Ext3 F p)) := by
    ext x; cases x <;> simp
  have card_sub_top : ∀ r : ℕ,
      Fintype.card {W' : Submodule F (⊤ : Submodule F (Ambient F p)) // Module.finrank F W' = r} =
      Fintype.card {W' : Submodule F (Ambient F p) // Module.finrank F W' = r} := fun r => by
    rw [← card_submodule_le_eq F (⊤ : Submodule F (Ambient F p)) r]
    exact Fintype.card_congr
      { toFun := fun ⟨W', _, hW'⟩ => ⟨W', hW'⟩
        invFun := fun ⟨W', hW'⟩ => ⟨W', le_top, hW'⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hflags := local_c1_c2_c12_flatBox F p (W := ⊤) (B := Finset.univ)
  rw [← huniv, card_sub_top 1, card_sub_top 2, Finset.card_univ, card_ext3 F p] at hflags
  have h61 := card_gr_6_1 F (finrank_ambient F p)
  have h62 := card_gr_6_2 F (finrank_ambient F p)
  have hm : (Fintype.card F) ^ 3 ≥ 4 := by
    have : 4 ^ 3 ≤ (Fintype.card F) ^ 3 := Nat.pow_le_pow_left hq 3
    omega
  have hc2m := c2_int ((Fintype.card F) ^ 3) (by omega)
  push_cast at hc2m
  rcases hflags with ⟨hc1, hc2, hc12⟩
  rw [h61] at hc1 hc2 hc12
  rw [h62] at hc2 hc12
  refine ⟨?_, ?_, ?_⟩
  · rw [hc1]; unfold f1_6 m0; push_cast; ring
  · have hmul := congrArg (fun z : ℤ => 6 * z) hc2
    push_cast at hmul
    rw [hmul]; unfold f2_6 c2_6 m0
    calc 6 * (N2 (Fintype.card F) + N1 (Fintype.card F) * (Fintype.card F : ℤ) ^ 3 +
          ↑(Nat.choose (Fintype.card F ^ 3) 2))
        = 6 * (N2 (Fintype.card F) + (Fintype.card F : ℤ) ^ 3 * N1 (Fintype.card F)) +
          (6 * ↑(Nat.choose (Fintype.card F ^ 3) 2)) := by ring
      _ = _ := by rw [hc2m]
  · have hmul := congrArg (fun z : ℤ => 6 * z) hc12
    push_cast at hmul
    rw [hmul]; unfold f12_6 c2_6 m0
    calc 6 * (N2 (Fintype.card F) * t1 (Fintype.card F) +
          2 * (N1 (Fintype.card F) * (Fintype.card F : ℤ) ^ 3 + ↑(Nat.choose (Fintype.card F ^ 3) 2)))
        = 6 * (N2 (Fintype.card F) * t1 (Fintype.card F) +
          2 * N1 (Fintype.card F) * (Fintype.card F : ℤ) ^ 3) +
          2 * (6 * ↑(Nat.choose (Fintype.card F ^ 3) 2)) := by ring
      _ = _ := by rw [hc2m]; ring

/-! ### 8. Rank-3 Hyperplane Partition (`flatsB, N, P1e, B3`) and `G4_high_flags` -/

private noncomputable def flatsB : Finset (Finset (Ground F p)) :=
  ((G4 F p).slice ∅ Finset.univ 3).filter (fun H => IsCoalesced F p H)

private noncomputable def flatsN : Finset (Finset (Ground F p)) :=
  ((G4 F p).slice ∅ Finset.univ 3).filter (fun H => ¬ IsCoalesced F p H ∧ (extPts F p H).card = 0)

private noncomputable def flatsP1e : Finset (Finset (Ground F p)) :=
  ((G4 F p).slice ∅ Finset.univ 3).filter (fun H => ¬ IsCoalesced F p H ∧ (extPts F p H).card = 1)

private noncomputable def flatsB3 : Finset (Finset (Ground F p)) :=
  ((G4 F p).slice ∅ Finset.univ 3).filter (fun H => ¬ IsCoalesced F p H ∧ 2 ≤ (extPts F p H).card)

private lemma slice3_eq_union :
    (G4 F p).slice ∅ Finset.univ 3 =
      flatsB F p ∪ flatsN F p ∪ flatsP1e F p ∪ flatsB3 F p := by
  ext H
  simp only [Finset.mem_union, flatsB, flatsN, flatsP1e, flatsB3, Finset.mem_filter]
  constructor
  · intro hH
    by_cases hc : IsCoalesced F p H
    · exact Or.inl (Or.inl (Or.inl ⟨hH, hc⟩))
    · have hcases : (extPts F p H).card = 0 ∨ (extPts F p H).card = 1 ∨
          2 ≤ (extPts F p H).card := by omega
      rcases hcases with h0 | h1 | h2
      · exact Or.inl (Or.inl (Or.inr ⟨hH, hc, h0⟩))
      · exact Or.inl (Or.inr ⟨hH, hc, h1⟩)
      · exact Or.inr ⟨hH, hc, h2⟩
  · rintro (((⟨hH, _⟩ | ⟨hH, _⟩) | ⟨hH, _⟩) | ⟨hH, _⟩) <;> exact hH

private lemma disj_flatsB_N : Disjoint (flatsB F p) (flatsN F p) := by
  rw [Finset.disjoint_left]; intro H h1 h2
  exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2

private lemma disj_flatsBN_P1e : Disjoint (flatsB F p ∪ flatsN F p) (flatsP1e F p) := by
  rw [Finset.disjoint_left]; intro H h1 h2
  have hx2 := (Finset.mem_filter.mp h2).2
  rcases Finset.mem_union.mp h1 with hB | hN
  · exact hx2.1 (Finset.mem_filter.mp hB).2
  · have := (Finset.mem_filter.mp hN).2.2; omega

private lemma disj_flatsBNP_B3 :
    Disjoint (flatsB F p ∪ flatsN F p ∪ flatsP1e F p) (flatsB3 F p) := by
  rw [Finset.disjoint_left]; intro H h1 h2
  have hx2 := (Finset.mem_filter.mp h2).2
  rcases Finset.mem_union.mp h1 with (hBN | hP)
  · rcases Finset.mem_union.mp hBN with hB | hN
    · exact hx2.1 (Finset.mem_filter.mp hB).2
    · have := (Finset.mem_filter.mp hN).2.2; omega
  · have := (Finset.mem_filter.mp hP).2.2; omega

private lemma mem_flatsB_iff {H : Finset (Ground F p)} :
    H ∈ flatsB F p ↔ ∃ L : Ext3 F p →ₗ[F] Ext3 F p, H = coalescedFlat F p L := by
  simp only [flatsB, Finset.mem_filter, slice3_mem_iff F p]
  constructor
  · rintro ⟨(⟨L, rfl⟩ | ⟨W, B, hdim, _, rfl⟩), hc⟩
    · exact ⟨L, rfl⟩
    · have h4 := hc.1
      rw [rk0, uRank_flatBox, hdim] at h4
      omega
  · rintro ⟨L, rfl⟩
    exact ⟨Or.inl ⟨L, rfl⟩, isCoalesced_coalescedFlat F p L⟩

private lemma card_flatsB_6 :
    (6 : ℤ) * ((flatsB F p).card : ℤ) = cB_6 (Fintype.card F) := by
  have heq : flatsB F p = Finset.univ.image (coalescedFlat F p) := by
    ext H
    rw [mem_flatsB_iff, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    exact ⟨fun ⟨L, h⟩ => ⟨L, h.symm⟩, fun ⟨L, h⟩ => ⟨L, h.symm⟩⟩
  rw [heq, Finset.card_image_of_injective _ (coalescedFlat_injective F p),
    Finset.card_univ, card_end_ext3 F p]
  unfold cB_6
  push_cast
  ring

private lemma local_flags_B {H : Finset (Ground F p)} (hH : H ∈ flatsB F p) :
    (G4 F p).c1 ∅ H = t2 (Fintype.card F) + 1 ∧
    (G4 F p).c2 ∅ H = t2 (Fintype.card F) + t2 (Fintype.card F) ∧
    (G4 F p).c12 ∅ H = t2 (Fintype.card F) * t1 (Fintype.card F) + 2 * t2 (Fintype.card F) := by
  obtain ⟨L, rfl⟩ := (mem_flatsB_iff F p).mp hH
  have hf := local_c1_c2_c12_flatBox F p (W := graphSub F p L) (B := {cosetOf F p L})
  rw [card_gr_3_1 F (finrank_graphSub F p L), card_gr_3_2 F (finrank_graphSub F p L),
    Finset.card_singleton] at hf
  rcases hf with ⟨h1, h2, h12⟩
  simp only [Nat.cast_one, show Nat.choose 1 2 = 0 by decide, Nat.cast_zero,
    add_zero] at h1 h2 h12
  unfold coalescedFlat
  refine ⟨by rw [h1], by rw [h2]; ring, by rw [h12]; ring⟩

private lemma mem_flatsN_iff {H : Finset (Ground F p)} :
    H ∈ flatsN F p ↔
      ∃ W : Submodule F (Ambient F p), Module.finrank F W = 3 ∧
        (¬ ∃ L : Ext3 F p →ₗ[F] Ext3 F p, W = graphSub F p L) ∧ H = flatBox F p W ∅ := by
  simp only [flatsN, Finset.mem_filter, slice3_mem_iff F p]
  constructor
  · rintro ⟨(⟨L, rfl⟩ | ⟨W, B, hdim, hno, rfl⟩), hnc, hcard⟩
    · exact False.elim (hnc (isCoalesced_coalescedFlat F p L))
    · rw [extPts_flatBox, Finset.card_eq_zero] at hcard
      subst hcard
      refine ⟨W, by simpa using hdim, ?_, rfl⟩
      rintro ⟨L, rfl⟩
      exact hno ⟨L, le_rfl, Finset.empty_subset _⟩
  · rintro ⟨W, hW3, hnoG, rfl⟩
    have hno : ¬ ∃ L, W ≤ graphSub F p L ∧ (∅ : Finset (Ext3 F p)) ⊆ {cosetOf F p L} := by
      rintro ⟨L, hWL, _⟩
      exact hnoG ⟨L, Submodule.eq_of_le_of_finrank_eq hWL (by rw [hW3, finrank_graphSub])⟩
    have hnc : ¬ IsCoalesced F p (flatBox F p W ∅) := fun hc => by
      have h4 := hc.1
      rw [rk0, uRank_flatBox, hW3, Finset.card_empty] at h4
      omega
    exact ⟨Or.inr ⟨W, ∅, by simp [hW3], hno, rfl⟩, hnc, by simp [extPts_flatBox]⟩

private lemma card_flatsN_6 :
    (6 : ℤ) * ((flatsN F p).card : ℤ) = cN_6 (Fintype.card F) := by
  let S30_all := Finset.univ.image
    (fun W : {W : Submodule F (Ambient F p) // Module.finrank F W = 3} => flatBox F p W.1 ∅)
  let S30_bad := Finset.univ.image
    (fun L : Ext3 F p →ₗ[F] Ext3 F p => flatBox F p (graphSub F p L) ∅)
  have hunion : S30_all = flatsN F p ∪ S30_bad := by
    ext H
    simp only [S30_all, S30_bad, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      mem_flatsN_iff F p]
    constructor
    · rintro ⟨⟨W, hW3⟩, rfl⟩
      by_cases hG : ∃ L, W = graphSub F p L
      · obtain ⟨L, rfl⟩ := hG
        exact Or.inr ⟨L, rfl⟩
      · exact Or.inl ⟨W, hW3, hG, rfl⟩
    · rintro (⟨W, hW3, _, rfl⟩ | ⟨L, rfl⟩)
      · exact ⟨⟨W, hW3⟩, rfl⟩
      · exact ⟨⟨graphSub F p L, finrank_graphSub F p L⟩, rfl⟩
  have hdisj : Disjoint (flatsN F p) S30_bad := by
    rw [Finset.disjoint_left]
    intro H h1 h2
    obtain ⟨W, _, hnoG, rfl⟩ := (mem_flatsN_iff F p).mp h1
    simp only [S30_bad, Finset.mem_image, Finset.mem_univ, true_and] at h2
    obtain ⟨L, hL⟩ := h2
    exact hnoG ⟨L, ((flatBox_inj F p).mp hL).1.symm⟩
  have hinj_all : Function.Injective
      (fun W : {W : Submodule F (Ambient F p) // Module.finrank F W = 3} => flatBox F p W.1 ∅) :=
    fun ⟨W₁, _⟩ ⟨W₂, _⟩ h => Subtype.ext ((flatBox_inj F p).mp h).1
  have hinj_bad : Function.Injective
      (fun L : Ext3 F p →ₗ[F] Ext3 F p => flatBox F p (graphSub F p L) ∅) :=
    fun _ _ h => graphSub_injective F p ((flatBox_inj F p).mp h).1
  have hcard_eq := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj_all,
    Finset.card_image_of_injective _ hinj_bad,
    Finset.card_univ, Finset.card_univ] at hcard_eq
  have hsub : (flatsN F p).card =
      Fintype.card {W : Submodule F (Ambient F p) // Module.finrank F W = 3} -
      Fintype.card (Ext3 F p →ₗ[F] Ext3 F p) := by omega
  have hle : Fintype.card (Ext3 F p →ₗ[F] Ext3 F p) ≤
      Fintype.card {W : Submodule F (Ambient F p) // Module.finrank F W = 3} := by omega
  have hcast : ((flatsN F p).card : ℤ) =
      (Fintype.card {W : Submodule F (Ambient F p) // Module.finrank F W = 3} : ℤ) -
      (Fintype.card (Ext3 F p →ₗ[F] Ext3 F p) : ℤ) := by
    have h := congrArg (fun x : ℕ => (x : ℤ)) hsub
    rw [Nat.cast_sub hle] at h
    exact h
  rw [hcast, card_gr_6_3 F (finrank_ambient F p), card_end_ext3 F p]
  unfold cN_6
  push_cast
  ring

private lemma local_flags_N {H : Finset (Ground F p)} (hH : H ∈ flatsN F p) :
    (G4 F p).c1 ∅ H = t2 (Fintype.card F) ∧
    (G4 F p).c2 ∅ H = t2 (Fintype.card F) ∧
    (G4 F p).c12 ∅ H = t2 (Fintype.card F) * t1 (Fintype.card F) := by
  obtain ⟨W, hW3, _, rfl⟩ := (mem_flatsN_iff F p).mp hH
  have hf := local_c1_c2_c12_flatBox F p (W := W) (B := ∅)
  rw [card_gr_3_1 F hW3, card_gr_3_2 F hW3, Finset.card_empty] at hf
  simp only [Nat.cast_zero, show Nat.choose 0 2 = 0 by decide, mul_zero, add_zero] at hf
  rcases hf with ⟨h1, h2, h12⟩
  exact ⟨h1, h2, h12⟩

private lemma mem_flatsP1e_iff {H : Finset (Ground F p)} :
    H ∈ flatsP1e F p ↔
      ∃ W : Submodule F (Ambient F p), ∃ α : Ext3 F p,
        Module.finrank F W = 2 ∧
        (¬ ∃ L : Ext3 F p →ₗ[F] Ext3 F p, W ≤ graphSub F p L ∧ α = cosetOf F p L) ∧
        H = flatBox F p W {α} := by
  simp only [flatsP1e, Finset.mem_filter, slice3_mem_iff F p]
  constructor
  · rintro ⟨(⟨L, rfl⟩ | ⟨W, B, hdim, hno, rfl⟩), hnc, hcard⟩
    · exact False.elim (hnc (isCoalesced_coalescedFlat F p L))
    · rw [extPts_flatBox, Finset.card_eq_one] at hcard
      obtain ⟨α, rfl⟩ := hcard
      rw [Finset.card_singleton] at hdim
      refine ⟨W, α, by omega, ?_, rfl⟩
      rintro ⟨L, hWL, rfl⟩
      exact hno ⟨L, hWL, Finset.Subset.rfl⟩
  · rintro ⟨W, α, hW2, hnoA, rfl⟩
    have hno : ¬ ∃ L, W ≤ graphSub F p L ∧ ({α} : Finset (Ext3 F p)) ⊆ {cosetOf F p L} := by
      rintro ⟨L, hWL, hsub⟩
      exact hnoA ⟨L, hWL, Finset.mem_singleton.mp (hsub (Finset.mem_singleton_self α))⟩
    have hnc : ¬ IsCoalesced F p (flatBox F p W {α}) := fun hc => by
      have h4 := hc.1
      rw [rk0, uRank_flatBox, hW2, Finset.card_singleton] at h4
      omega
    exact ⟨Or.inr ⟨W, {α}, by simp [hW2], hno, rfl⟩, hnc, by simp [extPts_flatBox]⟩

private lemma card_flatsP1e_6 :
    (6 : ℤ) * ((flatsP1e F p).card : ℤ) = cP1e_6 (Fintype.card F) := by
  let S21_all := Finset.univ.image
    (fun q : {W : Submodule F (Ambient F p) // Module.finrank F W = 2} × Ext3 F p =>
      flatBox F p q.1.1 {q.2})
  let bad2 : (Ext3 F p →ₗ[F] Ext3 F p) → Finset (Finset (Ground F p)) := fun L =>
    Finset.univ.image (fun W : {W' : Submodule F (graphSub F p L) // Module.finrank F W' = 2} =>
      flatBox F p (W.1.map (graphSub F p L).subtype) {cosetOf F p L})
  let S21_bad := Finset.univ.biUnion bad2
  have hunion : S21_all = flatsP1e F p ∪ S21_bad := by
    ext H
    simp only [S21_all, S21_bad, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_univ, true_and, mem_flatsP1e_iff F p]
    constructor
    · rintro ⟨⟨⟨W, hW2⟩, α⟩, rfl⟩
      by_cases hG : ∃ L : Ext3 F p →ₗ[F] Ext3 F p, W ≤ graphSub F p L ∧ α = cosetOf F p L
      · obtain ⟨L, hWL, rfl⟩ := hG
        right
        refine ⟨L, ?_⟩
        simp only [bad2, Finset.mem_image, Finset.mem_univ, true_and]
        have hmap : (W.comap (graphSub F p L).subtype).map (graphSub F p L).subtype = W :=
          Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hWL)
        refine ⟨⟨W.comap (graphSub F p L).subtype, ?_⟩, ?_⟩
        · rw [← Submodule.finrank_map_subtype_eq (graphSub F p L), hmap]; exact hW2
        · exact (flatBox_inj F p).mpr ⟨hmap, rfl⟩
      · exact Or.inl ⟨W, α, hW2, hG, rfl⟩
    · rintro (⟨W, α, hW2, _, rfl⟩ | ⟨L, hL⟩)
      · exact ⟨⟨⟨W, hW2⟩, α⟩, rfl⟩
      · simp only [bad2, Finset.mem_image, Finset.mem_univ, true_and] at hL
        obtain ⟨⟨W', hW'⟩, rfl⟩ := hL
        exact ⟨⟨⟨W'.map (graphSub F p L).subtype,
          by rw [Submodule.finrank_map_subtype_eq, hW']⟩, cosetOf F p L⟩, rfl⟩
  have hdisj : Disjoint (flatsP1e F p) S21_bad := by
    rw [Finset.disjoint_left]
    intro H h1 h2
    obtain ⟨W, α, _, hnoA, rfl⟩ := (mem_flatsP1e_iff F p).mp h1
    simp only [S21_bad, bad2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at h2
    obtain ⟨L, ⟨W', _⟩, hW'⟩ := h2
    have hfb := (flatBox_inj F p).mp hW'
    have hWL : W ≤ graphSub F p L := by
      rw [← hfb.1]
      exact Submodule.map_subtype_le _ _
    have hcos : α = cosetOf F p L := Finset.singleton_injective hfb.2.symm
    exact hnoA ⟨L, hWL, hcos⟩
  have hinj_all : Function.Injective
      (fun q : {W : Submodule F (Ambient F p) // Module.finrank F W = 2} × Ext3 F p =>
        flatBox F p q.1.1 {q.2}) := fun ⟨⟨W₁, _⟩, α₁⟩ ⟨⟨W₂, _⟩, α₂⟩ h => by
    have hfb := (flatBox_inj F p).mp h
    exact Prod.ext (Subtype.ext hfb.1) (Finset.singleton_injective hfb.2)
  have hcard_all : (S21_all.card : ℤ) = (Fintype.card F : ℤ) ^ 3 * N2 (Fintype.card F) := by
    rw [Finset.card_image_of_injective _ hinj_all, Finset.card_univ, Fintype.card_prod]
    push_cast
    rw [card_gr_6_2 F (finrank_ambient F p), card_ext3 F p]
    push_cast
    ring
  have hdisj_bad : ∀ L₁ ∈ (Finset.univ : Finset (Ext3 F p →ₗ[F] Ext3 F p)),
      ∀ L₂ ∈ (Finset.univ : Finset (Ext3 F p →ₗ[F] Ext3 F p)),
      L₁ ≠ L₂ → Disjoint (bad2 L₁) (bad2 L₂) := fun L₁ _ L₂ _ hne => by
    rw [Finset.disjoint_left]
    intro H h1 h2
    simp only [bad2, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨⟨W₁, hW₁⟩, rfl⟩ := h1
    obtain ⟨⟨W₂, _⟩, hW₂⟩ := h2
    have hfb := (flatBox_inj F p).mp hW₂
    have hcos : cosetOf F p L₁ = cosetOf F p L₂ := Finset.singleton_injective hfb.2.symm
    have hsub1 : W₁.map (graphSub F p L₁).subtype ≤ graphSub F p L₁ :=
      Submodule.map_subtype_le _ _
    have hsub2 : W₁.map (graphSub F p L₁).subtype ≤ graphSub F p L₂ := by
      rw [← hfb.1]
      exact Submodule.map_subtype_le _ _
    have h2 : 2 ≤ Module.finrank F (graphSub F p L₁ ⊓ graphSub F p L₂ : Submodule F (Ambient F p)) := by
      have hdim2 : Module.finrank F (W₁.map (graphSub F p L₁).subtype) = 2 := by
        rw [Submodule.finrank_map_subtype_eq, hW₁]
      exact hdim2.symm.le.trans (Submodule.finrank_mono (le_inf hsub1 hsub2))
    have h1d := finrank_inf_graphSub_le_one F p hne hcos
    exact absurd (h2.trans h1d) (by decide)
  have hcard_bad_each : ∀ L : Ext3 F p →ₗ[F] Ext3 F p, ((bad2 L).card : ℤ) = t2 (Fintype.card F) := by
    intro L
    have hinjL : Function.Injective
        (fun W : {W' : Submodule F (graphSub F p L) // Module.finrank F W' = 2} =>
          flatBox F p (W.1.map (graphSub F p L).subtype) {cosetOf F p L}) := fun ⟨W₁, _⟩ ⟨W₂, _⟩ h => by
      exact Subtype.ext (Submodule.map_injective_of_injective
        (f := (graphSub F p L).subtype) Subtype.val_injective ((flatBox_inj F p).mp h).1)
    change ((Finset.univ.image _).card : ℤ) = _
    rw [Finset.card_image_of_injective _ hinjL, Finset.card_univ,
      card_gr_3_2 F (finrank_graphSub F p L)]
  have hcard_bad : (S21_bad.card : ℤ) = (Fintype.card F : ℤ) ^ 9 * t2 (Fintype.card F) := by
    have hbu := Finset.card_biUnion (s := (Finset.univ : Finset (Ext3 F p →ₗ[F] Ext3 F p)))
      (t := bad2) (fun L₁ h1 L₂ h2 hne => hdisj_bad L₁ h1 L₂ h2 hne)
    change ((Finset.univ.biUnion bad2).card : ℤ) = _
    rw [hbu]
    push_cast
    rw [Finset.sum_congr rfl (fun L _ => hcard_bad_each L), Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, card_end_ext3 F p]
    push_cast; ring
  have hcard_eq : (S21_all.card : ℤ) = ((flatsP1e F p).card : ℤ) + (S21_bad.card : ℤ) := by
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj] at this
    exact_mod_cast this
  rw [hcard_all, hcard_bad] at hcard_eq
  have hsub : ((flatsP1e F p).card : ℤ) =
      (Fintype.card F : ℤ) ^ 3 * N2 (Fintype.card F) -
      (Fintype.card F : ℤ) ^ 9 * t2 (Fintype.card F) := by linarith
  rw [hsub]
  unfold cP1e_6 m0
  ring

private lemma local_flags_P1e {H : Finset (Ground F p)} (hH : H ∈ flatsP1e F p) :
    (G4 F p).c1 ∅ H = t1 (Fintype.card F) + 1 ∧
    (G4 F p).c2 ∅ H = 1 + t1 (Fintype.card F) ∧
    (G4 F p).c12 ∅ H = t1 (Fintype.card F) + 2 * t1 (Fintype.card F) := by
  obtain ⟨W, α, hW2, _, rfl⟩ := (mem_flatsP1e_iff F p).mp hH
  have hf := local_c1_c2_c12_flatBox F p (W := W) (B := {α})
  rw [card_gr_2_1 F hW2, card_subspace_dim_self F p hW2, Finset.card_singleton] at hf
  simp only [Nat.cast_one, show Nat.choose 1 2 = 0 by decide, Nat.cast_zero,
    mul_one, add_zero] at hf
  rcases hf with ⟨h1, h2, h12⟩
  refine ⟨h1, by rw [h2], by rw [h12]; ring⟩

private lemma mem_flatsB3_iff {H : Finset (Ground F p)} :
    H ∈ flatsB3 F p ↔
      (∃ W : Submodule F (Ambient F p), ∃ B : Finset (Ext3 F p),
        Module.finrank F W = 1 ∧ B.card = 2 ∧ H = flatBox F p W B) ∨
      (∃ B : Finset (Ext3 F p), B.card = 3 ∧ H = flatBox F p ⊥ B) := by
  simp only [flatsB3, Finset.mem_filter, slice3_mem_iff F p]
  constructor
  · rintro ⟨(⟨L, rfl⟩ | ⟨W, B, hdim, _, rfl⟩), hnc, hcard⟩
    · exact False.elim (hnc (isCoalesced_coalescedFlat F p L))
    · rw [extPts_flatBox] at hcard
      have h23 : B.card = 2 ∨ B.card = 3 := by omega
      rcases h23 with h2 | h3
      · exact Or.inl ⟨W, B, by omega, h2, rfl⟩
      · have hW0 : W = ⊥ :=
          (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot]; omega)).symm
        subst hW0
        exact Or.inr ⟨B, h3, rfl⟩
  · rintro (⟨W, B, hW1, hB2, rfl⟩ | ⟨B, hB3, rfl⟩)
    · have hno : ¬ ∃ L, W ≤ graphSub F p L ∧ B ⊆ {cosetOf F p L} := by
        rintro ⟨L, _, hsub⟩
        have h1 := (Finset.card_le_card hsub).trans (by simp : ({cosetOf F p L} : Finset _).card ≤ 1)
        omega
      have hnc : ¬ IsCoalesced F p (flatBox F p W B) := fun hc => by
        have h4 := hc.1
        rw [rk0, uRank_flatBox, hW1, hB2] at h4
        omega
      exact ⟨Or.inr ⟨W, B, by omega, hno, rfl⟩, hnc, by rw [extPts_flatBox, hB2]⟩
    · have hno : ¬ ∃ L, (⊥ : Submodule F (Ambient F p)) ≤ graphSub F p L ∧ B ⊆ {cosetOf F p L} := by
        rintro ⟨L, _, hsub⟩
        have h1 := (Finset.card_le_card hsub).trans (by simp : ({cosetOf F p L} : Finset _).card ≤ 1)
        omega
      have hnc : ¬ IsCoalesced F p (flatBox F p ⊥ B) := fun hc => by
        have h4 := hc.1
        rw [rk0, uRank_flatBox, finrank_bot, hB3] at h4
        omega
      exact ⟨Or.inr ⟨⊥, B, by rw [finrank_bot, hB3], hno, rfl⟩, hnc,
        by rw [extPts_flatBox, hB3]; decide⟩

private lemma card_flatsB3_6 (hq : 4 ≤ Fintype.card F) :
    (6 : ℤ) * ((flatsB3 F p).card : ℤ) = cB3_6 (Fintype.card F) := by
  let S12 := (Finset.univ ×ˢ (Finset.univ : Finset (Ext3 F p)).powersetCard 2).image
    (fun q : {W : Submodule F (Ambient F p) // Module.finrank F W = 1} × Finset (Ext3 F p) =>
      flatBox F p q.1.1 q.2)
  let S03 := ((Finset.univ : Finset (Ext3 F p)).powersetCard 3).image
    (fun B : Finset (Ext3 F p) => flatBox F p ⊥ B)
  have heq : flatsB3 F p = S12 ∪ S03 := by
    ext H
    rw [mem_flatsB3_iff F p, Finset.mem_union]
    simp only [S12, S03, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro (⟨W, B, hW1, hB2, rfl⟩ | ⟨B, hB3, rfl⟩)
      · exact Or.inl ⟨⟨⟨W, hW1⟩, B⟩, hB2, rfl⟩
      · exact Or.inr ⟨B, hB3, rfl⟩
    · rintro (⟨⟨⟨W, hW1⟩, B⟩, hB2, rfl⟩ | ⟨B, hB3, rfl⟩)
      · exact Or.inl ⟨W, B, hW1, hB2, rfl⟩
      · exact Or.inr ⟨B, hB3, rfl⟩
  have hdisj : Disjoint S12 S03 := by
    rw [Finset.disjoint_left]
    simp only [S12, S03, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      Finset.mem_powersetCard, true_and, not_exists, not_and]
    rintro _ ⟨⟨⟨W, hW1⟩, B⟩, _, rfl⟩ B' hB3 heq'
    have hh := ((flatBox_inj F p).mp heq').1
    have hdim := congrArg (fun U : Submodule F (Ambient F p) => Module.finrank F U) hh
    rw [hW1, finrank_bot] at hdim
    omega
  have hinj12 : Function.Injective
      (fun q : {W : Submodule F (Ambient F p) // Module.finrank F W = 1} × Finset (Ext3 F p) =>
        flatBox F p q.1.1 q.2) := fun ⟨⟨W₁, _⟩, B₁⟩ ⟨⟨W₂, _⟩, B₂⟩ h => by
    have hh := (flatBox_inj F p).mp h
    exact Prod.ext (Subtype.ext hh.1) hh.2
  have hinj03 : Function.Injective (fun B : Finset (Ext3 F p) => flatBox F p ⊥ B) :=
    fun _ _ h => ((flatBox_inj F p).mp h).2
  have hcard : (flatsB3 F p).card =
      Fintype.card {W : Submodule F (Ambient F p) // Module.finrank F W = 1} *
        Nat.choose ((Fintype.card F) ^ 3) 2 +
      Nat.choose ((Fintype.card F) ^ 3) 3 := by
    rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinj12, Finset.card_image_of_injective _ hinj03,
      Finset.card_product, Finset.card_univ, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, card_ext3 F p]
  have hm : (Fintype.card F) ^ 3 ≥ 4 := by
    have : 4 ^ 3 ≤ (Fintype.card F) ^ 3 := Nat.pow_le_pow_left hq 3
    omega
  have hc2m := c2_int ((Fintype.card F) ^ 3) (by omega)
  have hc3m := c3_int ((Fintype.card F) ^ 3) (by omega)
  have hmul := congrArg (fun n : ℕ => (6 : ℤ) * (n : ℤ)) hcard
  push_cast at hmul
  rw [mul_add, mul_left_comm, hc2m, hc3m, card_gr_6_1 F (finrank_ambient F p)] at hmul
  rw [hmul]
  unfold cB3_6 c2_6 c3_6 m0
  push_cast; ring

private lemma local_flags_B3 {H : Finset (Ground F p)} (hH : H ∈ flatsB3 F p) :
    (G4 F p).c1 ∅ H = 3 ∧
    (G4 F p).c2 ∅ H = 3 ∧
    (G4 F p).c12 ∅ H = 6 := by
  rcases (mem_flatsB3_iff F p).mp hH with ⟨W, B, hW1, hB2, rfl⟩ | ⟨B, hB3, rfl⟩
  · have hf := local_c1_c2_c12_flatBox F p (W := W) (B := B)
    rw [card_subspace_dim_self F p hW1, card_subspace_lt_zero F p (by omega : Module.finrank F W < 2),
      hB2] at hf
    simp only [show Nat.choose 2 2 = 1 by decide, Nat.cast_one, Nat.cast_zero,
      Nat.cast_ofNat] at hf
    rcases hf with ⟨h1, h2, h12⟩
    refine ⟨by omega, by rw [h2]; ring, by rw [h12]; ring⟩
  · have hf := local_c1_c2_c12_flatBox F p (W := ⊥) (B := B)
    rw [card_subspace_lt_zero F p (by rw [finrank_bot]; omega),
      card_subspace_lt_zero F p (by rw [finrank_bot]; omega), hB3] at hf
    simp only [show Nat.choose 3 2 = 3 by decide, Nat.cast_zero, Nat.cast_ofNat] at hf
    rcases hf with ⟨h1, h2, h12⟩
    refine ⟨by omega, by rw [h2]; ring, by rw [h12]; ring⟩

private lemma sum_slice3_partition (hq : 4 ≤ Fintype.card F)
    (g : Finset (Ground F p) → ℤ) (vB vN vP1e vB3 : ℤ)
    (hB : ∀ H ∈ flatsB F p, g H = vB)
    (hN : ∀ H ∈ flatsN F p, g H = vN)
    (hP1e : ∀ H ∈ flatsP1e F p, g H = vP1e)
    (hB3 : ∀ H ∈ flatsB3 F p, g H = vB3) :
    6 * ∑ H ∈ (G4 F p).slice ∅ Finset.univ 3, g H =
      cB_6 (Fintype.card F) * vB + cN_6 (Fintype.card F) * vN +
      cP1e_6 (Fintype.card F) * vP1e + cB3_6 (Fintype.card F) * vB3 := by
  rw [slice3_eq_union F p,
    Finset.sum_union (disj_flatsBNP_B3 F p),
    Finset.sum_union (disj_flatsBN_P1e F p),
    Finset.sum_union (disj_flatsB_N F p)]
  rw [Finset.sum_congr rfl hB, Finset.sum_congr rfl hN,
    Finset.sum_congr rfl hP1e, Finset.sum_congr rfl hB3]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    card_flatsB_6 F p, card_flatsN_6 F p, card_flatsP1e_6 F p, card_flatsB3_6 F p hq]

/-- Exact `6`-scaled high flag `f`-vector entries (`c3, c13, c23, c123`) of `G4 F p`. -/
theorem G4_high_flags (hq : 4 ≤ Fintype.card F) :
    6 * (G4 F p).c3 ∅ Finset.univ = f3_6 (Fintype.card F) ∧
    6 * (G4 F p).c13 ∅ Finset.univ = f13_6 (Fintype.card F) ∧
    6 * (G4 F p).c23 ∅ Finset.univ = f23_6 (Fintype.card F) ∧
    6 * (G4 F p).c123 ∅ Finset.univ = f123_6 (Fintype.card F) := by
  let q : ℤ := (Fintype.card F : ℤ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [FinMatroid.c3]
    have h := sum_slice3_partition F p hq (fun _ => 1) 1 1 1 1
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    simpa [f3_6] using h
  · rw [FinMatroid.c13]
    have h := sum_slice3_partition F p hq (fun H => (G4 F p).c1 ∅ H)
      (t2 q + 1) (t2 q) (t1 q + 1) 3
      (fun _ hH => (local_flags_B F p hH).1)
      (fun _ hH => (local_flags_N F p hH).1)
      (fun _ hH => (local_flags_P1e F p hH).1)
      (fun _ hH => (local_flags_B3 F p hH).1)
    simpa [f13_6] using h
  · rw [FinMatroid.c23]
    have h := sum_slice3_partition F p hq (fun H => (G4 F p).c2 ∅ H)
      (t2 q + t2 q) (t2 q) (1 + t1 q) 3
      (fun _ hH => (local_flags_B F p hH).2.1)
      (fun _ hH => (local_flags_N F p hH).2.1)
      (fun _ hH => (local_flags_P1e F p hH).2.1)
      (fun _ hH => (local_flags_B3 F p hH).2.1)
    simpa [f23_6] using h
  · rw [FinMatroid.c123]
    have h := sum_slice3_partition F p hq (fun H => (G4 F p).c12 ∅ H)
      (t2 q * t1 q + 2 * t2 q) (t2 q * t1 q) (t1 q + 2 * t1 q) 6
      (fun _ hH => (local_flags_B F p hH).2.2)
      (fun _ hH => (local_flags_N F p hH).2.2)
      (fun _ hH => (local_flags_P1e F p hH).2.2)
      (fun _ hH => (local_flags_B3 F p hH).2.2)
    simpa [f123_6] using h

/-- Combined theorem: all 7 `6`-scaled flags `(rk ≤ 3)` of `G4 F p` match `f*_6 q`. -/
theorem G4_flags_eq_poly (hq : 4 ≤ Fintype.card F) :
    6 * (G4 F p).c1 ∅ Finset.univ = f1_6 (Fintype.card F) ∧
    6 * (G4 F p).c2 ∅ Finset.univ = f2_6 (Fintype.card F) ∧
    6 * (G4 F p).c12 ∅ Finset.univ = f12_6 (Fintype.card F) ∧
    6 * (G4 F p).c3 ∅ Finset.univ = f3_6 (Fintype.card F) ∧
    6 * (G4 F p).c13 ∅ Finset.univ = f13_6 (Fintype.card F) ∧
    6 * (G4 F p).c23 ∅ Finset.univ = f23_6 (Fintype.card F) ∧
    6 * (G4 F p).c123 ∅ Finset.univ = f123_6 (Fintype.card F) :=
  let hlo := G4_low_flags F p hq
  let hhi := G4_high_flags F p hq
  ⟨hlo.1, hlo.2.1, hlo.2.2, hhi.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2⟩

/-! ### 9. Tutte 3-Connectivity of `G_{4, 6, q}` (`hq : 4 ≤ Fintype.card F`) -/

private lemma card_flatBox_eq (W : Submodule F (Ambient F p)) (B : Finset (Ext3 F p)) :
    (flatBox F p W B).card =
      Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} + B.card := by
  rw [card_ground_eq F p, projPts_flatBox, extPts_flatBox]
  congr 1
  rw [← card_submodule_le_eq F W 1, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun ⟨⟨L, hL1⟩, hLW⟩ => ⟨L, hLW, hL1⟩
      invFun := fun ⟨L, hLW, hL1⟩ => ⟨⟨L, hL1⟩, hLW⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

private lemma card_le_of_rkG4_le_two (hq : 4 ≤ Fintype.card F) {A : Finset (Ground F p)}
    (hA : rkG4 F p A ≤ 2) : (A.card : ℤ) ≤ (Fintype.card F : ℤ) + 1 := by
  have hnc : ¬ IsCoalesced F p A := fun hc => by simp [rkG4, hc] at hA
  have hr0 : rk0 F p A ≤ 2 := by simpa [rkG4, hnc] using hA
  have hu : uRank F p A ≤ 2 := by unfold rk0 at hr0; omega
  have hsub := Finset.card_le_card (subset_flatBox_self F p A)
  rw [card_flatBox_eq F p] at hsub
  have hd : Module.finrank F (projSpan F p A) = 0 ∨
      Module.finrank F (projSpan F p A) = 1 ∨ Module.finrank F (projSpan F p A) = 2 := by
    unfold uRank at hu; omega
  have hsub_z : (A.card : ℤ) ≤
      (Fintype.card {W' : Submodule F (projSpan F p A) // Module.finrank F W' = 1} : ℤ) +
        ((extPts F p A).card : ℤ) := by exact_mod_cast hsub
  rcases hd with h0 | h1 | h2
  · rw [card_subspace_lt_zero F p (by omega : Module.finrank F (projSpan F p A) < 1)] at hsub_z
    simp only [Nat.cast_zero, zero_add] at hsub_z
    unfold uRank at hu
    have : ((extPts F p A).card : ℤ) ≤ 2 := by exact_mod_cast (show (extPts F p A).card ≤ 2 by omega)
    have hq_z : (4 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hq
    linarith
  · rw [card_subspace_dim_self F p h1] at hsub_z
    simp only [Nat.cast_one] at hsub_z
    unfold uRank at hu
    have : ((extPts F p A).card : ℤ) ≤ 1 := by exact_mod_cast (show (extPts F p A).card ≤ 1 by omega)
    have hq_z : (4 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hq
    linarith
  · rw [card_gr_2_1 F h2] at hsub_z
    unfold uRank at hu
    have hB0 : (extPts F p A).card = 0 := by omega
    rw [hB0] at hsub_z
    unfold t1 at hsub_z
    simpa using hsub_z

private lemma card_le_of_rkG4_le_three (hq : 4 ≤ Fintype.card F) {A : Finset (Ground F p)}
    (hA : rkG4 F p A ≤ 3) :
    (A.card : ℤ) ≤ (Fintype.card F : ℤ) ^ 2 + (Fintype.card F : ℤ) + 2 := by
  have hq_z : (4 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hq
  by_cases hc : IsCoalesced F p A
  · rcases hc with ⟨_, L, hL⟩
    have hsub : A ⊆ coalescedFlat F p L :=
      (subset_flatBox_self F p A).trans ((flatBox_subset_iff F p).mpr hL)
    have hcard := Finset.card_le_card hsub
    rw [coalescedFlat, card_flatBox_eq F p, Finset.card_singleton] at hcard
    have hcard_z : (A.card : ℤ) ≤
        (Fintype.card {W' : Submodule F (graphSub F p L) // Module.finrank F W' = 1} : ℤ) + 1 := by
      exact_mod_cast hcard
    rw [card_gr_3_1 F (finrank_graphSub F p L)] at hcard_z
    unfold t2 at hcard_z
    linarith
  · have hr0 : rk0 F p A ≤ 3 := by simpa [rkG4, hc] using hA
    have hu : uRank F p A ≤ 3 := by unfold rk0 at hr0; omega
    have hsub := Finset.card_le_card (subset_flatBox_self F p A)
    rw [card_flatBox_eq F p] at hsub
    have hsub_z : (A.card : ℤ) ≤
        (Fintype.card {W' : Submodule F (projSpan F p A) // Module.finrank F W' = 1} : ℤ) +
          ((extPts F p A).card : ℤ) := by exact_mod_cast hsub
    have hd : Module.finrank F (projSpan F p A) = 0 ∨
        Module.finrank F (projSpan F p A) = 1 ∨
        Module.finrank F (projSpan F p A) = 2 ∨
        Module.finrank F (projSpan F p A) = 3 := by
      unfold uRank at hu; omega
    rcases hd with h0 | h1 | h2 | h3
    · rw [card_subspace_lt_zero F p (by omega : Module.finrank F (projSpan F p A) < 1)] at hsub_z
      simp only [Nat.cast_zero, zero_add] at hsub_z
      unfold uRank at hu
      have : ((extPts F p A).card : ℤ) ≤ 3 := by exact_mod_cast (show (extPts F p A).card ≤ 3 by omega)
      nlinarith
    · rw [card_subspace_dim_self F p h1] at hsub_z
      simp only [Nat.cast_one] at hsub_z
      unfold uRank at hu
      have : ((extPts F p A).card : ℤ) ≤ 2 := by exact_mod_cast (show (extPts F p A).card ≤ 2 by omega)
      nlinarith
    · rw [card_gr_2_1 F h2] at hsub_z
      unfold uRank at hu
      have : ((extPts F p A).card : ℤ) ≤ 1 := by exact_mod_cast (show (extPts F p A).card ≤ 1 by omega)
      unfold t1 at hsub_z
      nlinarith
    · rw [card_gr_3_1 F h3] at hsub_z
      unfold uRank at hu
      have hB0 : (extPts F p A).card = 0 := by omega
      rw [hB0] at hsub_z
      simp only [Nat.cast_zero, add_zero] at hsub_z
      unfold t2 at hsub_z
      linarith

lemma card_ground_eq_poly :
    (Fintype.card (Ground F p) : ℤ) = N1 (Fintype.card F) + (Fintype.card F : ℤ) ^ 3 := by
  rw [Fintype.card_sum]
  push_cast
  rw [card_gr_6_1 F (finrank_ambient F p), card_ext3 F p]
  push_cast; rfl

private lemma ground_card_exceeds_sep (hq : 4 ≤ Fintype.card F) {A : Finset (Ground F p)}
    (h1 : rkG4 F p A ≤ 2) (h2 : rkG4 F p Aᶜ ≤ 3) : False := by
  have hc1 := card_le_of_rkG4_le_two F p hq h1
  have hc2 := card_le_of_rkG4_le_three F p hq h2
  have hsum : (A.card : ℤ) + (Aᶜ.card : ℤ) = (Fintype.card (Ground F p) : ℤ) := by
    exact_mod_cast Finset.card_add_card_compl A
  rw [card_ground_eq_poly F p] at hsum
  have hq_z : (4 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hq
  unfold N1 at hsum
  nlinarith [sq_nonneg (Fintype.card F : ℤ), pow_nonneg (by omega : (0 : ℤ) ≤ Fintype.card F) 3]

/-- **Tutte 3-connectivity of `G_{4, 6, q}`** for every finite field `F` with `|F| ≥ 4`. -/
theorem G4_isThreeConnected (hq : 4 ≤ Fintype.card F) : (G4 F p).IsThreeConnected := by
  have hS := G4_isSimple F p
  have hr := G4_rank_eq_four F p hq
  have hrk_ge_one : ∀ S : Finset (Ground F p), 1 ≤ S.card → 1 ≤ rkG4 F p S := fun S hS1 => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have h1 : (G4 F p).rk {x} = 1 := hS {x} (by simp)
    have hle := (G4 F p).rk_mono (Finset.singleton_subset_iff.mpr hx)
    change rkG4 F p {x} = 1 at h1
    change rkG4 F p {x} ≤ rkG4 F p S at hle
    omega
  have hrk_ge_two : ∀ S : Finset (Ground F p), 2 ≤ S.card → 2 ≤ rkG4 F p S := fun S hS2 => by
    obtain ⟨T, hTS, hT2⟩ := Finset.exists_subset_card_eq hS2
    have h2 : (G4 F p).rk T = 2 := by rw [hS T (by omega), hT2]
    have hle := (G4 F p).rk_mono hTS
    change rkG4 F p T = 2 at h2
    change rkG4 F p T ≤ rkG4 F p S at hle
    omega
  refine ⟨?_, ?_⟩
  · intro A hA hAc
    rw [hr]
    change 5 ≤ rkG4 F p A + rkG4 F p Aᶜ
    by_contra hlt
    have h1 := hrk_ge_one A hA
    have h2 := hrk_ge_one Aᶜ hAc
    by_cases ha2 : rkG4 F p A ≤ 2
    · exact ground_card_exceeds_sep F p hq ha2 (by omega)
    · have hc2 : rkG4 F p Aᶜ ≤ 2 := by omega
      have ha3 : rkG4 F p A ≤ 3 := by omega
      have hcomp : Aᶜᶜ = A := compl_compl A
      exact ground_card_exceeds_sep F p hq (A := Aᶜ) hc2 (by rwa [hcomp])
  · intro A hA hAc
    rw [hr]
    change 6 ≤ rkG4 F p A + rkG4 F p Aᶜ
    by_contra hlt
    have h1 := hrk_ge_two A hA
    have h2 := hrk_ge_two Aᶜ hAc
    by_cases ha2 : rkG4 F p A ≤ 2
    · exact ground_card_exceeds_sep F p hq ha2 (by omega)
    · have hc2 : rkG4 F p Aᶜ ≤ 2 := by omega
      have ha3 : rkG4 F p A ≤ 3 := by omega
      have hcomp : Aᶜᶜ = A := compl_compl A
      exact ground_card_exceeds_sep F p hq (A := Aᶜ) hc2 (by rwa [hcomp])

end GroundAndRank

end LwwConj47.ConstructionG4
