module

public import LwwConj47.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Direct Sums, Boolean Matroids, and Multiplicativity of `χ_M^2(t, t)`

Proves directly from Definition 1.1:
1. `directSum M₁ M₂` preserves `IsSimple` and adds ranks.
2. `(directSum M₁ M₂).chi2DiagPoly = M₁.chi2DiagPoly * M₂.chi2DiagPoly`.
3. `boolMatroid k` (`U_{k, k}` on `Fin k`) has `chi2DiagPoly = (X^2 - X + 1)^k`, with exact
   low-degree coefficients `coeff 0 = 1`, `coeff 1 = -k`, `2 * coeff 2 = k * (k + 1)`,
   and strict sign alternation on `0 ≤ j ≤ 2k`.
4. Products of strictly sign-alternating polynomials of degrees `d₁, d₂` are strictly
   sign-alternating of degree `d₁ + d₂`.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace LwwConj47.DirectSum

open LwwConj47.FinMatroid

/-! ### 1. Direct Sum of Finite Matroids -/

section DirectSumDef

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Left projection of `A : Finset (α ⊕ β)`. -/
def leftPart (A : Finset (α ⊕ β)) : Finset α :=
  Finset.univ.filter (fun a => Sum.inl a ∈ A)

/-- Right projection of `A : Finset (α ⊕ β)`. -/
def rightPart (A : Finset (α ⊕ β)) : Finset β :=
  Finset.univ.filter (fun b => Sum.inr b ∈ A)

omit [Fintype β] in
@[simp] lemma mem_leftPart {A : Finset (α ⊕ β)} {a : α} :
    a ∈ leftPart A ↔ Sum.inl a ∈ A := by simp [leftPart]

omit [Fintype α] in
@[simp] lemma mem_rightPart {A : Finset (α ⊕ β)} {b : β} :
    b ∈ rightPart A ↔ Sum.inr b ∈ A := by simp [rightPart]

lemma card_sum_eq (A : Finset (α ⊕ β)) :
    A.card = (leftPart A).card + (rightPart A).card := by
  have him : A = (leftPart A).image Sum.inl ∪ (rightPart A).image Sum.inr := by
    ext x; cases x <;> simp
  have hdisj : Disjoint ((leftPart A).image Sum.inl) ((rightPart A).image Sum.inr) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, not_exists, not_and]
    rintro _ ⟨_, _, rfl⟩ _ _ h; cases h
  conv_lhs => rw [him]
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

omit [Fintype β] in
lemma leftPart_mono {A B : Finset (α ⊕ β)} (h : A ⊆ B) : leftPart A ⊆ leftPart B :=
  fun _ ha => mem_leftPart.mpr (h (mem_leftPart.mp ha))

omit [Fintype α] in
lemma rightPart_mono {A B : Finset (α ⊕ β)} (h : A ⊆ B) : rightPart A ⊆ rightPart B :=
  fun _ hb => mem_rightPart.mpr (h (mem_rightPart.mp hb))

omit [Fintype β] in
lemma leftPart_union (A B : Finset (α ⊕ β)) : leftPart (A ∪ B) = leftPart A ∪ leftPart B := by
  ext a; simp [Finset.mem_union]

omit [Fintype α] in
lemma rightPart_union (A B : Finset (α ⊕ β)) : rightPart (A ∪ B) = rightPart A ∪ rightPart B := by
  ext b; simp [Finset.mem_union]

omit [Fintype β] in
lemma leftPart_inter (A B : Finset (α ⊕ β)) : leftPart (A ∩ B) = leftPart A ∩ leftPart B := by
  ext a; simp [Finset.mem_inter]

omit [Fintype α] in
lemma rightPart_inter (A B : Finset (α ⊕ β)) : rightPart (A ∩ B) = rightPart A ∩ rightPart B := by
  ext b; simp [Finset.mem_inter]

lemma leftPart_univ : leftPart (Finset.univ : Finset (α ⊕ β)) = Finset.univ := by ext a; simp
lemma rightPart_univ : rightPart (Finset.univ : Finset (α ⊕ β)) = Finset.univ := by ext b; simp

/-- Equivalence `Finset (α ⊕ β) ≃ Finset α × Finset β`. -/
def finsetSumEquiv : Finset (α ⊕ β) ≃ Finset α × Finset β where
  toFun A := (leftPart A, rightPart A)
  invFun p := p.1.image Sum.inl ∪ p.2.image Sum.inr
  left_inv A := by ext x; cases x <;> simp
  right_inv p := by
    ext x
    · simp
    · simp

lemma subset_iff_parts {A B : Finset (α ⊕ β)} :
    A ⊆ B ↔ leftPart A ⊆ leftPart B ∧ rightPart A ⊆ rightPart B := by
  constructor
  · intro h; exact ⟨leftPart_mono h, rightPart_mono h⟩
  · rintro ⟨hL, hR⟩ x hx
    cases x with
    | inl a => exact mem_leftPart.mp (hL (mem_leftPart.mpr hx))
    | inr b => exact mem_rightPart.mp (hR (mem_rightPart.mpr hx))

/-- Direct sum `M₁ ⊕ M₂` of two finite matroids. -/
def directSum (M₁ : FinMatroid α) (M₂ : FinMatroid β) : FinMatroid (α ⊕ β) where
  rk A := M₁.rk (leftPart A) + M₂.rk (rightPart A)
  rk_le_card A := by
    rw [card_sum_eq A]
    exact Nat.add_le_add (M₁.rk_le_card _) (M₂.rk_le_card _)
  rk_mono _ _ h := Nat.add_le_add (M₁.rk_mono (leftPart_mono h)) (M₂.rk_mono (rightPart_mono h))
  rk_submod A B := by
    rw [leftPart_union, rightPart_union, leftPart_inter, rightPart_inter]
    have h1 := M₁.rk_submod (leftPart A) (leftPart B)
    have h2 := M₂.rk_submod (rightPart A) (rightPart B)
    omega

lemma directSum_rank (M₁ : FinMatroid α) (M₂ : FinMatroid β) :
    (directSum M₁ M₂).rank = M₁.rank + M₂.rank := by
  change M₁.rk (leftPart Finset.univ) + M₂.rk (rightPart Finset.univ) = M₁.rank + M₂.rank
  rw [leftPart_univ, rightPart_univ]
  rfl

lemma directSum_isSimple {M₁ : FinMatroid α} {M₂ : FinMatroid β}
    (h₁ : M₁.IsSimple) (h₂ : M₂.IsSimple) : (directSum M₁ M₂).IsSimple := by
  intro A hA
  change M₁.rk (leftPart A) + M₂.rk (rightPart A) = A.card
  rw [card_sum_eq A] at hA ⊢
  rw [h₁ (leftPart A) (by omega), h₂ (rightPart A) (by omega)]

/-- **Multiplicativity of `χ^2(t, t)` under direct sum**, proved directly from Definition 1.1. -/
theorem chi2DiagPoly_directSum (M₁ : FinMatroid α) (M₂ : FinMatroid β) :
    (directSum M₁ M₂).chi2DiagPoly = M₁.chi2DiagPoly * M₂.chi2DiagPoly := by
  unfold chi2DiagPoly
  rw [Finset.sum_mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun A₁ _ => finsetSumEquiv A₁) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact finsetSumEquiv.injective h
  · intro p _; exact ⟨finsetSumEquiv.symm p, Finset.mem_univ _, finsetSumEquiv.apply_symm_apply p⟩
  · intro A₁ _
    dsimp only [finsetSumEquiv]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun A₂ _ => finsetSumEquiv A₂) ?_ ?_ ?_ ?_
    · intro A₂ hA₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hA₂ ⊢
      exact subset_iff_parts.mp hA₂
    · intro _ _ _ _ h; exact finsetSumEquiv.injective h
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨finsetSumEquiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        finsetSumEquiv.apply_symm_apply p⟩
      rw [subset_iff_parts]
      have hpair := finsetSumEquiv.apply_symm_apply p
      have hL : leftPart (finsetSumEquiv.symm p) = p.1 := congrArg Prod.fst hpair
      have hR : rightPart (finsetSumEquiv.symm p) = p.2 := congrArg Prod.snd hpair
      rw [hL, hR]; exact hp
    · intro A₂ _
      simp only [finsetSumEquiv, Equiv.coe_fn_mk]
      have hc1 := card_sum_eq A₁
      have hc2 := card_sum_eq A₂
      have hr : (directSum M₁ M₂).rank = M₁.rank + M₂.rank := directSum_rank M₁ M₂
      have h1L : M₁.rk (leftPart A₁) ≤ M₁.rank := M₁.rk_mono (Finset.subset_univ _)
      have h1R : M₂.rk (rightPart A₁) ≤ M₂.rank := M₂.rk_mono (Finset.subset_univ _)
      have h2L : M₁.rk (leftPart A₂) ≤ M₁.rank := M₁.rk_mono (Finset.subset_univ _)
      have h2R : M₂.rk (rightPart A₂) ≤ M₂.rank := M₂.rk_mono (Finset.subset_univ _)
      have hexp :
          ((directSum M₁ M₂).rank - (directSum M₁ M₂).rk A₁) +
            ((directSum M₁ M₂).rank - (directSum M₁ M₂).rk A₂) =
          ((M₁.rank - M₁.rk (leftPart A₁)) + (M₁.rank - M₁.rk (leftPart A₂))) +
            ((M₂.rank - M₂.rk (rightPart A₁)) + (M₂.rank - M₂.rk (rightPart A₂))) := by
        change (directSum M₁ M₂).rank - (M₁.rk (leftPart A₁) + M₂.rk (rightPart A₁)) +
          ((directSum M₁ M₂).rank - (M₁.rk (leftPart A₂) + M₂.rk (rightPart A₂))) = _
        omega
      have hsign :
          A₁.card + A₂.card =
            ((leftPart A₁).card + (leftPart A₂).card) +
              ((rightPart A₁).card + (rightPart A₂).card) := by omega
      rw [hexp, hsign, pow_add, pow_add, map_mul]
      ring

end DirectSumDef

/-! ### 2. Boolean Matroids `U_{k, k}` and `(X^2 - X + 1)^k` -/

/-- The Boolean matroid `U_{k, k}` on `Fin k` (all subsets independent). -/
def boolMatroid (k : ℕ) : FinMatroid (Fin k) where
  rk A := A.card
  rk_le_card _ := le_rfl
  rk_mono _ _ h := Finset.card_le_card h
  rk_submod A B := by rw [Finset.card_union_add_card_inter]

lemma boolMatroid_rank (k : ℕ) : (boolMatroid k).rank = k := by
  change (Finset.univ : Finset (Fin k)).card = k
  simp

lemma boolMatroid_isSimple (k : ℕ) : (boolMatroid k).IsSimple := fun _ _ => rfl

/-- The rank-1 Boolean matroid `U_{1, 1}` on `Unit`. -/
def unitMatroid : FinMatroid Unit where
  rk A := A.card
  rk_le_card _ := le_rfl
  rk_mono _ _ h := Finset.card_le_card h
  rk_submod A B := by rw [Finset.card_union_add_card_inter]

lemma chi2DiagPoly_unitMatroid :
    unitMatroid.chi2DiagPoly = Polynomial.X ^ 2 - Polynomial.X + 1 := by
  have huniv : (Finset.univ : Finset (Finset Unit)) = {∅, {()}} := by
    ext A
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : () ∈ A
    · right; ext ⟨⟩; simp [h]
    · left; ext ⟨⟩; simp [h]
  unfold chi2DiagPoly
  simp only [huniv, Finset.sum_pair (by decide : (∅ : Finset Unit) ≠ {()}),
    Finset.filter_insert, Finset.filter_singleton, Finset.empty_subset, Finset.Subset.rfl,
    show ¬({()} : Finset Unit) ⊆ ∅ by decide, ↓reduceIte, Finset.sum_singleton]
  have hr : unitMatroid.rank = 1 := by decide
  have hr0 : unitMatroid.rk ∅ = 0 := rfl
  have hr1 : unitMatroid.rk {()} = 1 := rfl
  rw [hr, hr0, hr1]
  simp only [Finset.card_empty, Finset.card_singleton]
  simp
  ring

private lemma chi2DiagPoly_congr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M₁ : FinMatroid α) (M₂ : FinMatroid β)
    (hrk : ∀ A : Finset α, M₂.rk (A.map e.toEmbedding) = M₁.rk A) :
    M₁.chi2DiagPoly = M₂.chi2DiagPoly := by
  have hrank : M₂.rank = M₁.rank := by
    have h := hrk Finset.univ
    have hm : Finset.univ.map e.toEmbedding = Finset.univ := by
      ext b; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
      exact ⟨e.symm b, by simp⟩
    rw [hm] at h; exact h
  unfold chi2DiagPoly
  refine Finset.sum_bij (fun A₁ _ => A₁.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro A₁ _ A₁' _ h
    ext a
    have := Finset.ext_iff.mp h (e a)
    simpa using this
  · intro B₁ _
    refine ⟨B₁.map e.symm.toEmbedding, Finset.mem_univ _, ?_⟩
    ext b; simp
  · intro A₁ _
    refine Finset.sum_bij (fun A₂ _ => A₂.map e.toEmbedding) ?_ ?_ ?_ ?_
    · intro A₂ hA₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA₂ ⊢
      exact Finset.map_subset_map.mpr hA₂
    · intro A₂ _ A₂' _ h
      ext a
      have := Finset.ext_iff.mp h (e a)
      simpa using this
    · intro B₂ hB₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB₂
      refine ⟨B₂.map e.symm.toEmbedding, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro a ha
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        exact ⟨e a, hB₂ (Finset.mem_map.mpr ⟨a, ha, rfl⟩), by simp⟩
      · ext b; simp
    · intro A₂ _
      rw [Finset.card_map, Finset.card_map, hrank, hrk A₁, hrk A₂]

theorem chi2DiagPoly_boolMatroid (k : ℕ) :
    (boolMatroid k).chi2DiagPoly = (Polynomial.X ^ 2 - Polynomial.X + 1) ^ k := by
  induction k with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext A; simp [Finset.eq_empty_of_isEmpty]
    unfold chi2DiagPoly
    simp only [huniv, Finset.sum_singleton, Finset.filter_singleton, Finset.Subset.rfl, ↓reduceIte,
      boolMatroid_rank]
    simp [boolMatroid]
  | succ k ih =>
    have he : Fin (k + 1) ≃ Fin k ⊕ Unit :=
      { toFun := fun i => if h : i.val < k then Sum.inl ⟨i.val, h⟩ else Sum.inr ()
        invFun := Sum.elim Fin.castSucc (fun _ => Fin.last k)
        left_inv := fun i => by
          dsimp
          split_ifs with h
          · ext; simp
          · ext; simp; omega
        right_inv := fun x => by
          cases x with
          | inl j => simp [j.isLt]
          | inr u => cases u; simp }
    have hcongr := chi2DiagPoly_congr he (boolMatroid (k + 1)) (directSum (boolMatroid k) unitMatroid)
      (fun A => by
        change (leftPart (A.map he.toEmbedding)).card + (rightPart (A.map he.toEmbedding)).card = A.card
        rw [← card_sum_eq, Finset.card_map])
    rw [hcongr, chi2DiagPoly_directSum, ih, chi2DiagPoly_unitMatroid,
      pow_succ (Polynomial.X ^ 2 - Polynomial.X + 1) k]

/-! ### 3. Sign Alternation and Low-Degree Coefficients of `(X^2 - X + 1)^k` -/

/-- Product of two strictly sign-alternating polynomials of exact degrees `d₁, d₂` is strictly
sign-alternating of degree `d₁ + d₂`. -/
lemma mul_strict_alt {P Q : ℤ[X]} {d₁ d₂ : ℕ}
    (hP_pos : ∀ j ≤ d₁, 0 < (-1 : ℤ) ^ j * P.coeff j)
    (hP_zero : ∀ j, d₁ < j → P.coeff j = 0)
    (hQ_pos : ∀ j ≤ d₂, 0 < (-1 : ℤ) ^ j * Q.coeff j)
    (hQ_zero : ∀ j, d₂ < j → Q.coeff j = 0) :
    (∀ j ≤ d₁ + d₂, 0 < (-1 : ℤ) ^ j * (P * Q).coeff j) ∧
    (∀ j, d₁ + d₂ < j → (P * Q).coeff j = 0) := by
  constructor
  · intro j hj
    rw [Polynomial.coeff_mul, Finset.mul_sum]
    have hterm_nn : ∀ x ∈ Finset.antidiagonal j,
        0 ≤ (-1 : ℤ) ^ j * (P.coeff x.1 * Q.coeff x.2) := by
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : x.1 ≤ d₁
      · by_cases h2 : x.2 ≤ d₂
        · have heq : (-1 : ℤ) ^ j * (P.coeff x.1 * Q.coeff x.2) =
              ((-1 : ℤ) ^ x.1 * P.coeff x.1) * ((-1 : ℤ) ^ x.2 * Q.coeff x.2) := by
            rw [← hx, pow_add]; ring
          rw [heq]
          exact le_of_lt (mul_pos (hP_pos x.1 h1) (hQ_pos x.2 h2))
        · rw [hQ_zero x.2 (by omega), mul_zero, mul_zero]
      · rw [hP_zero x.1 (by omega), zero_mul, mul_zero]
    let a := min j d₁
    let b := j - a
    have hab : (a, b) ∈ Finset.antidiagonal j := by
      rw [Finset.mem_antidiagonal]; dsimp [a, b]; omega
    have ha : a ≤ d₁ := min_le_right j d₁
    have hb : b ≤ d₂ := by dsimp [a, b]; omega
    have hpos_ab : 0 < (-1 : ℤ) ^ j * (P.coeff a * Q.coeff b) := by
      have heq : (-1 : ℤ) ^ j * (P.coeff a * Q.coeff b) =
          ((-1 : ℤ) ^ a * P.coeff a) * ((-1 : ℤ) ^ b * Q.coeff b) := by
        have hsum : a + b = j := by dsimp [a, b]; omega
        rw [← hsum, pow_add]; ring
      rw [heq]
      exact mul_pos (hP_pos a ha) (hQ_pos b hb)
    exact Finset.sum_pos' hterm_nn ⟨(a, b), hab, hpos_ab⟩
  · intro j hj
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : d₁ < x.1
    · rw [hP_zero x.1 h1, zero_mul]
    · rw [hQ_zero x.2 (by omega), mul_zero]

lemma pow_trinomial_alt (k : ℕ) :
    (∀ j ≤ 2 * k, 0 < (-1 : ℤ) ^ j * ((Polynomial.X ^ 2 - Polynomial.X + 1 : ℤ[X]) ^ k).coeff j) ∧
    (∀ j, 2 * k < j → ((Polynomial.X ^ 2 - Polynomial.X + 1 : ℤ[X]) ^ k).coeff j = 0) := by
  induction k with
  | zero =>
    refine ⟨fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; simp,
      fun j hj => by rw [pow_zero, Polynomial.coeff_one]; simp [show j ≠ 0 by omega]⟩
  | succ k ih =>
    rw [pow_succ (Polynomial.X ^ 2 - Polynomial.X + 1 : ℤ[X]) k]
    have hbase_pos : ∀ j ≤ 2, 0 < (-1 : ℤ) ^ j * (Polynomial.X ^ 2 - Polynomial.X + 1 : ℤ[X]).coeff j := by
      intro j hj
      rcases j with _ | _ | _ | j
      · simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      · simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      · simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      · omega
    have hbase_zero : ∀ j, 2 < j → (Polynomial.X ^ 2 - Polynomial.X + 1 : ℤ[X]).coeff j = 0 := by
      intro j hj
      rcases j with _ | _ | _ | j
      · omega
      · omega
      · omega
      · simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    have hm := mul_strict_alt ih.1 ih.2 hbase_pos hbase_zero
    simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using hm

lemma pow_trinomial_low_coeffs (k : ℕ) :
    ((Polynomial.X ^ 2 - Polynomial.X + 1 : ℤ[X]) ^ k).coeff 0 = 1 ∧
    ((Polynomial.X ^ 2 - Polynomial.X + 1 : ℤ[X]) ^ k).coeff 1 = -(k : ℤ) ∧
    2 * ((Polynomial.X ^ 2 - Polynomial.X + 1 : ℤ[X]) ^ k).coeff 2 = (k : ℤ) * ((k : ℤ) + 1) := by
  induction k with
  | zero => simp [Polynomial.coeff_one]
  | succ k ih =>
    rcases ih with ⟨h0, h1, h2⟩
    set Q : ℤ[X] := (Polynomial.X ^ 2 - Polynomial.X + 1 : ℤ[X]) ^ k
    have hstep : (Polynomial.X ^ 2 - Polynomial.X + 1 : ℤ[X]) ^ (k + 1) =
        Q * Polynomial.X ^ 2 - Q * Polynomial.X ^ 1 + Q := by
      rw [pow_succ (Polynomial.X ^ 2 - Polynomial.X + 1 : ℤ[X]) k]; ring
    rw [hstep]
    have hc0 : (Q * Polynomial.X ^ 2 - Q * Polynomial.X ^ 1 + Q).coeff 0 = Q.coeff 0 := by
      simp
    have hc1 : (Q * Polynomial.X ^ 2 - Q * Polynomial.X ^ 1 + Q).coeff 1 = Q.coeff 1 - Q.coeff 0 := by
      simp [Polynomial.coeff_mul_X_pow']; ring
    have hc2 : (Q * Polynomial.X ^ 2 - Q * Polynomial.X ^ 1 + Q).coeff 2 =
        Q.coeff 2 - Q.coeff 1 + Q.coeff 0 := by
      simp [Polynomial.coeff_mul_X_pow']; ring
    refine ⟨by rw [hc0, h0], by rw [hc1, h1, h0]; push_cast; ring, ?_⟩
    rw [hc2]
    push_cast
    linarith

end LwwConj47.DirectSum
