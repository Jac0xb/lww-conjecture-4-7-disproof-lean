module

public import LwwConj47.Defs
public import LwwConj47.Lattice
public import LwwConj47.RankLe3
public import LwwConj47.MRDCode3
public import LwwConj47.GrassmannCount3
public import LwwConj47.ExactPoly
public import LwwConj47.ConstructionG4
public import LwwConj47.DirectSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Main Theorems Settling Lazzaro–Wakefield–Weiss Conjecture 4.7

Closes all six theorems of `Challenge.lean` unconditionally:
1. `chi2DiagPoly_u23_calibration`: `χ_{U_{2,3}}^2(t, t) = 1 - 3t + 5t^2 - 3t^3 + t^4`.
2. `chi2DiagPoly_logConcave_of_rank_le_three` & `chi2DiagPoly_strictly_logConcave_of_rank_two_three`.
3. `exists_simple_threeConnected_rank4_chi2_not_logConcave`: sharp minimal prime-power witness
   `G_{4, 6, 27}` over `𝔽_{27} = Ext3 (ZMod 3) 3`.
4. `rank4_chi2_logConcavity_ratio_arbitrarily_small`: arbitrarily large 3-connected rank-4
   counterexamples `G_{4, 6, p}` with `C * c_6^2 < c_5 * c_7`.
5. `exists_simple_rank_ge_four_chi2_not_logConcave`: simple rank-`r` counterexamples
   `G_{4, 6, p} ⊕ U_{r-4, r-4}` for every `r ≥ 4` and every ratio `C : ℕ`.
-/

@[expose] public section

namespace LwwConj47

open LwwConj47.FinMatroid
open LwwConj47.RankLe3
open LwwConj47.MRD3
open LwwConj47.ExactPoly
open LwwConj47.ConstructionG4
open LwwConj47.DirectSum

section PrivateHelpers

/-- Connects all 9 coefficients of `(G4 F p).chi2DiagPoly` to `chiC0_6 .. chiC8_6 (Fintype.card F)`. -/
private lemma G4_chi2_coeffs_scaled (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hq : 4 ≤ Fintype.card F) :
    let q : ℤ := (Fintype.card F : ℤ)
    let M := G4 F p
    6 * M.chi2DiagPoly.coeff 0 = chiC8_6 q ∧
    6 * M.chi2DiagPoly.coeff 1 = -chiC7_6 q ∧
    6 * M.chi2DiagPoly.coeff 2 = chiC6_6 q ∧
    6 * M.chi2DiagPoly.coeff 3 = -chiC5_6 q ∧
    6 * M.chi2DiagPoly.coeff 4 = chiC4_6 q ∧
    6 * M.chi2DiagPoly.coeff 5 = -chiC3_6 q ∧
    6 * M.chi2DiagPoly.coeff 6 = chiC2_6 q ∧
    6 * M.chi2DiagPoly.coeff 7 = -chiC1_6 q ∧
    6 * M.chi2DiagPoly.coeff 8 = chiC0_6 q := by
  dsimp only
  have hS := G4_isSimple F p
  have hr := G4_rank_eq_four F p hq
  have hc := (G4 F p).chi2DiagPoly_rk4_coeffs hS hr
  have hf := G4_flags_eq_poly F p hq
  dsimp only at hc
  rcases hc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩
  rcases hf with ⟨hf1, hf2, hf12, hf3, hf13, hf23, hf123⟩
  unfold chiC0_6 chiC1_6 chiC2_6 chiC3_6 chiC4_6 chiC5_6 chiC6_6 chiC7_6 chiC8_6
  refine ⟨by rw [hc0]; ring, by rw [hc1]; linarith, by rw [hc2]; linarith,
    by rw [hc3]; linarith, by rw [hc4]; linarith, by rw [hc5]; linarith,
    by rw [hc6]; linarith, by rw [hc7]; linarith, by rw [hc8]; ring⟩

private lemma G4_chi2_sign_alt (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hq : 4 ≤ Fintype.card F) :
    (∀ k ≤ 8, 0 < (-1 : ℤ) ^ k * (G4 F p).chi2DiagPoly.coeff k) ∧
    (∀ k, 8 < k → (G4 F p).chi2DiagPoly.coeff k = 0) := by
  have hr := G4_rank_eq_four F p hq
  have hsc := G4_chi2_coeffs_scaled F p hq
  have hpos := chiC_6_pos (Fintype.card F : ℤ) (by exact_mod_cast hq)
  dsimp only at hsc
  rcases hsc with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  rcases hpos with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩
  refine ⟨?_, fun k hk => (G4 F p).chi2DiagPoly_coeff_eq_zero_of_gt (by omega)⟩
  intro k hk
  interval_cases k
  · simp only [pow_zero, one_mul]; omega
  · simp only [pow_one, neg_mul, one_mul]; omega
  · norm_num; omega
  · norm_num; omega
  · norm_num; omega
  · norm_num; omega
  · norm_num; omega
  · norm_num; omega
  · norm_num; omega

private instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

private lemma G4_witness_over_field (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hq : 26 ≤ Fintype.card F) :
    (G4 F p).IsSimple ∧ (G4 F p).IsThreeConnected ∧ (G4 F p).rank = 4 ∧
    (∀ k ≤ 8, 0 < (-1 : ℤ) ^ k * (G4 F p).chi2DiagPoly.coeff k) ∧
    (∀ k, 8 < k → (G4 F p).chi2DiagPoly.coeff k = 0) ∧
    ((G4 F p).chi2DiagPoly.coeff 2) ^ 2 <
      (G4 F p).chi2DiagPoly.coeff 1 * (G4 F p).chi2DiagPoly.coeff 3 := by
  have hq4 : 4 ≤ Fintype.card F := by omega
  have halt := G4_chi2_sign_alt F p hq4
  have hsc := G4_chi2_coeffs_scaled F p hq4
  dsimp only at hsc
  have htur := turan36_pos_of_ge_26 (Fintype.card F : ℤ) (by exact_mod_cast hq)
  refine ⟨G4_isSimple F p, G4_isThreeConnected F p hq4, G4_rank_eq_four F p hq4,
    halt.1, halt.2, ?_⟩
  have h1 := hsc.2.1
  have h2 := hsc.2.2.1
  have h3 := hsc.2.2.2.1
  have h36 : 36 * ((G4 F p).chi2DiagPoly.coeff 2) ^ 2 <
      36 * ((G4 F p).chi2DiagPoly.coeff 1 * (G4 F p).chi2DiagPoly.coeff 3) := by
    have hL : 36 * ((G4 F p).chi2DiagPoly.coeff 2) ^ 2 =
        (6 * (G4 F p).chi2DiagPoly.coeff 2) ^ 2 := by ring
    have hR : 36 * ((G4 F p).chi2DiagPoly.coeff 1 * (G4 F p).chi2DiagPoly.coeff 3) =
        (-(6 * (G4 F p).chi2DiagPoly.coeff 3)) * (-(6 * (G4 F p).chi2DiagPoly.coeff 1)) := by ring
    rw [hL, hR, h1, h2, h3]
    linarith
  linarith

private lemma poly_mul_turan_ineq (P Q : Polynomial ℤ) (q : ℤ) (k C : ℕ)
    (hq26 : 26 ≤ q)
    (hCBq : (C : ℤ) * (49 + 11 * (k : ℤ) + 3 * (k : ℤ) * ((k : ℤ) + 1)) ^ 2 + 1 ≤ q)
    (hP0 : P.coeff 0 = 1)
    (hP1 : 6 * P.coeff 1 = -chiC7_6 q)
    (hP2 : 6 * P.coeff 2 = chiC6_6 q)
    (hP3 : 6 * P.coeff 3 = -chiC5_6 q)
    (hQ0 : Q.coeff 0 = 1)
    (hQ1 : Q.coeff 1 = -(k : ℤ))
    (hQ2 : 2 * Q.coeff 2 = (k : ℤ) * ((k : ℤ) + 1))
    (hQ3 : Q.coeff 3 ≤ 0)
    (hPQ2_nn : 0 ≤ (P * Q).coeff 2) :
    (C : ℤ) * ((P * Q).coeff 2) ^ 2 < (P * Q).coeff 1 * (P * Q).coeff 3 := by
  have hM1 : (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]
    simp [Finset.sum_range_succ]
  have hM2 : (P * Q).coeff 2 = P.coeff 0 * Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 * Q.coeff 0 := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]
    simp [Finset.sum_range_succ]
  have hM3 : (P * Q).coeff 3 =
      P.coeff 0 * Q.coeff 3 + P.coeff 1 * Q.coeff 2 + P.coeff 2 * Q.coeff 1 + P.coeff 3 * Q.coeff 0 := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]
    simp [Finset.sum_range_succ]
  have hQ2_nn : 0 ≤ Q.coeff 2 := by
    have : (0 : ℤ) ≤ (k : ℤ) * ((k : ℤ) + 1) := by positivity
    linarith
  have hc5_lb := chiC5_6_ge q (by omega)
  have hc7_lb := chiC7_6_ge q (by omega)
  have hc6_ub := chiC6_6_le q hq26
  have hc7_ub := chiC7_6_le q hq26
  have hpos := chiC_6_pos q (by omega)
  have hc6_pos : 0 < chiC6_6 q := hpos.2.2.2.2.2.2.1
  have hc7_pos : 0 < chiC7_6 q := hpos.2.2.2.2.2.2.2.1
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
  have hd1_lb : 3 * q ^ 11 ≤ -(6 * (P * Q).coeff 1) := by
    rw [hM1, hP0, hQ0, hQ1]; linarith
  have hd3_lb : 6 * q ^ 12 ≤ -(6 * (P * Q).coeff 3) := by
    rw [hM3, hP0, hQ0, hQ1]
    have hterm1 : 0 ≤ (-(6 * P.coeff 1)) * Q.coeff 2 := mul_nonneg (by linarith) hQ2_nn
    have hterm2 : 0 ≤ (6 * P.coeff 2) * (k : ℤ) := mul_nonneg (by linarith) hk0
    linarith
  set Bz : ℤ := 49 + 11 * (k : ℤ) + 3 * (k : ℤ) * ((k : ℤ) + 1)
  have hd2_ub : 6 * (P * Q).coeff 2 ≤ Bz * q ^ 11 := by
    rw [hM2, hP0, hQ0, hQ1]
    have h1 : 6 * (1 * Q.coeff 2 + P.coeff 1 * -(k : ℤ) + P.coeff 2 * 1) =
        3 * (2 * Q.coeff 2) + (k : ℤ) * (-(6 * P.coeff 1)) + 6 * P.coeff 2 := by ring
    rw [h1, hQ2, hP1, hP2, neg_neg]
    have hq11_ge1 : (1 : ℤ) ≤ q ^ 11 := one_le_pow₀ (by omega)
    have hkprod : (0 : ℤ) ≤ 3 * (k : ℤ) * ((k : ℤ) + 1) := by positivity
    have ht1 : 3 * (k : ℤ) * ((k : ℤ) + 1) ≤ 3 * (k : ℤ) * ((k : ℤ) + 1) * q ^ 11 := by
      simpa using mul_le_mul_of_nonneg_left hq11_ge1 hkprod
    have ht2 : (k : ℤ) * chiC7_6 q ≤ 11 * (k : ℤ) * q ^ 11 := by
      have := mul_le_mul_of_nonneg_left hc7_ub hk0
      linarith only [this, show (k : ℤ) * (11 * q ^ 11) = 11 * (k : ℤ) * q ^ 11 by ring]
    have hB_exp : Bz * q ^ 11 =
        49 * q ^ 11 + 11 * (k : ℤ) * q ^ 11 + 3 * (k : ℤ) * ((k : ℤ) + 1) * q ^ 11 := by
      dsimp only [Bz]; ring
    linarith only [ht1, ht2, hc6_ub, hB_exp]
  have hq_pos : 0 < q := by omega
  have hq22_pos : 0 < q ^ 22 := by positivity
  have hprod : 18 * q ^ 23 ≤ (-(6 * (P * Q).coeff 3)) * (-(6 * (P * Q).coeff 1)) := by
    have h1 := mul_le_mul hd3_lb hd1_lb (by positivity)
      (by linarith only [hd3_lb, show (0 : ℤ) ≤ 6 * q ^ 12 by positivity])
    linarith only [h1, show 6 * q ^ 12 * (3 * q ^ 11) = 18 * q ^ 23 by ring]
  have hsq : (6 * (P * Q).coeff 2) ^ 2 ≤ Bz ^ 2 * q ^ 22 := by
    have hnn : 0 ≤ 6 * (P * Q).coeff 2 := by linarith only [hPQ2_nn]
    have h1 : (6 * (P * Q).coeff 2) ^ 2 ≤ (Bz * q ^ 11) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hd2_ub hd2_ub hnn (by linarith only [hnn, hd2_ub])
    linarith only [h1, show (Bz * q ^ 11) ^ 2 = Bz ^ 2 * q ^ 22 by ring]
  have hC0 : (0 : ℤ) ≤ (C : ℤ) := Nat.cast_nonneg C
  have h1 : (C : ℤ) * (6 * (P * Q).coeff 2) ^ 2 ≤ (C : ℤ) * (Bz ^ 2 * q ^ 22) :=
    mul_le_mul_of_nonneg_left hsq hC0
  have h2 : (C : ℤ) * Bz ^ 2 < 18 * q := by linarith only [hCBq, hq_pos]
  have h3 : (C : ℤ) * (Bz ^ 2 * q ^ 22) < 18 * q ^ 23 := by
    have hL : (C : ℤ) * (Bz ^ 2 * q ^ 22) = ((C : ℤ) * Bz ^ 2) * q ^ 22 := by ring
    have hR : 18 * q ^ 23 = (18 * q) * q ^ 22 := by ring
    rw [hL, hR]
    exact mul_lt_mul_of_pos_right h2 hq22_pos
  have hstrict36 : (C : ℤ) * (6 * (P * Q).coeff 2) ^ 2 <
      (-(6 * (P * Q).coeff 3)) * (-(6 * (P * Q).coeff 1)) := by linarith only [h1, h3, hprod]
  have h36 : 36 * ((C : ℤ) * ((P * Q).coeff 2) ^ 2) <
      36 * ((P * Q).coeff 1 * (P * Q).coeff 3) := by
    have hL : 36 * ((C : ℤ) * ((P * Q).coeff 2) ^ 2) =
        (C : ℤ) * (6 * (P * Q).coeff 2) ^ 2 := by ring
    have hR : 36 * ((P * Q).coeff 1 * (P * Q).coeff 3) =
        (-(6 * (P * Q).coeff 3)) * (-(6 * (P * Q).coeff 1)) := by ring
    rw [hL, hR]
    exact hstrict36
  linarith only [h36]

end PrivateHelpers

/-- **Calibration Check:** On `U_{2, 3}`, `χ_M^2(t, t) = 1 - 3t + 5t^2 - 3t^3 + t^4`. -/
theorem chi2DiagPoly_u23_calibration :
    ∀ (M : FinMatroid (Fin 3)),
      (∀ A : Finset (Fin 3), M.rk A = min 2 A.card) →
      M.chi2DiagPoly =
        1 - 3 * Polynomial.X + 5 * Polynomial.X ^ 2 - 3 * Polynomial.X ^ 3 + Polynomial.X ^ 4 :=
  chi2DiagPoly_u23_calibration_proof

/-- **Main Theorem 1 (Exact Lower Rank Threshold — Rank `≤ 3` Is Always Log-Concave).** -/
theorem chi2DiagPoly_logConcave_of_rank_le_three :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      M.rank ≤ 3 →
      (∀ k ≤ 2 * M.rank, 0 < (-1 : ℤ) ^ k * M.chi2DiagPoly.coeff k) ∧
      (∀ k, 2 * M.rank < k → M.chi2DiagPoly.coeff k = 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        M.chi2DiagPoly.coeff (k - 1) * M.chi2DiagPoly.coeff (k + 1) ≤
          (M.chi2DiagPoly.coeff k) ^ 2) :=
  chi2DiagPoly_logConcave_of_rank_le_three_proof

/-- **Strict Log-Concavity for Ranks `2` and `3`.** -/
theorem chi2DiagPoly_strictly_logConcave_of_rank_two_three :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α),
      2 ≤ M.rank → M.rank ≤ 3 →
      ∀ k : ℕ, 1 ≤ k → k < 2 * M.rank →
        M.chi2DiagPoly.coeff (k - 1) * M.chi2DiagPoly.coeff (k + 1) <
          (M.chi2DiagPoly.coeff k) ^ 2 :=
  chi2DiagPoly_strictly_logConcave_of_rank_two_three_proof

/-- **Main Theorem 2a (Disproof of Conjecture 4.7 at Minimal Rank `4`):**
Witnessed by the sharp minimal prime-power matroid `G_{4, 6, 27}` over `𝔽_{27} = Ext3 (ZMod 3) 3`. -/
theorem exists_simple_threeConnected_rank4_chi2_not_logConcave :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (M : FinMatroid α),
      M.IsSimple ∧ M.IsThreeConnected ∧ M.rank = 4 ∧
      (∀ k ≤ 8, 0 < (-1 : ℤ) ^ k * M.chi2DiagPoly.coeff k) ∧
      (∀ k, 8 < k → M.chi2DiagPoly.coeff k = 0) ∧
      (M.chi2DiagPoly.coeff 2) ^ 2 <
        M.chi2DiagPoly.coeff 1 * M.chi2DiagPoly.coeff 3 := by
  let F := Ext3 (ZMod 3) 3
  have : CharP F 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
  have hcard : Fintype.card F = 27 := by
    change Fintype.card (Ext3 (ZMod 3) 3) = 27
    rw [card_ext3 (ZMod 3) 3, ZMod.card 3]
    decide
  refine ⟨Ground F 3, inferInstance, inferInstance, G4 F 3, ?_⟩
  exact G4_witness_over_field F 3 (by omega)

/-- **Main Theorem 2b (Arbitrarily Small Log-Concavity Ratio at Rank `4`).** -/
theorem rank4_chi2_logConcavity_ratio_arbitrarily_small :
    ∀ C N : ℕ, ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (M : FinMatroid α),
      N ≤ Fintype.card α ∧ M.IsSimple ∧ M.IsThreeConnected ∧ M.rank = 4 ∧
      (∀ k ≤ 8, 0 < (-1 : ℤ) ^ k * M.chi2DiagPoly.coeff k) ∧
      (∀ k, 8 < k → M.chi2DiagPoly.coeff k = 0) ∧
      (C : ℤ) * (M.chi2DiagPoly.coeff 2) ^ 2 <
        M.chi2DiagPoly.coeff 1 * M.chi2DiagPoly.coeff 3 := by
  intro C N
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 26 (max N (134 * C + 1)))
  have : Fact p.Prime := ⟨hp_prime⟩
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hp26 : 26 ≤ p := le_trans (le_max_left _ _) hp_ge
  have hpN : N ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp_ge
  have hpC : 134 * C + 1 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp_ge
  have hq4 : 4 ≤ Fintype.card (ZMod p) := by rw [hcard]; omega
  have hq26 : (26 : ℤ) ≤ (Fintype.card (ZMod p) : ℤ) := by rw [hcard]; exact_mod_cast hp26
  have hcard_ground : N ≤ Fintype.card (Ground (ZMod p) p) := by
    have hpoly := card_ground_eq_poly (ZMod p) p
    rw [hcard] at hpoly
    have hq1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (show 1 ≤ p by omega)
    have hN_le : (N : ℤ) ≤ (Fintype.card (Ground (ZMod p) p) : ℤ) := by
      rw [hpoly]; unfold N1
      have hNp : (N : ℤ) ≤ (p : ℤ) := by exact_mod_cast hpN
      have h0 : (0 : ℤ) ≤ (p : ℤ) := by omega
      nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5]
    exact_mod_cast hN_le
  have halt := G4_chi2_sign_alt (ZMod p) p hq4
  have hsc := G4_chi2_coeffs_scaled (ZMod p) p hq4
  dsimp only at hsc
  set q : ℤ := (Fintype.card (ZMod p) : ℤ)
  have hc5 := chiC5_6_ge q (by omega)
  have hc7 := chiC7_6_ge q (by omega)
  have hc6 := chiC6_6_le q hq26
  have hc6_pos := (chiC_6_pos q (by omega)).2.2.2.2.2.2.1
  have hq_pos : 0 < q := by omega
  have hq22_pos : 0 < q ^ 22 := by positivity
  have hprod_lb : 18 * q ^ 23 ≤ chiC5_6 q * chiC7_6 q := by
    have h1 : 6 * q ^ 12 * (3 * q ^ 11) ≤ chiC5_6 q * chiC7_6 q :=
      mul_le_mul hc5 hc7 (by positivity) (by linarith [show (0 : ℤ) ≤ 6 * q ^ 12 by positivity])
    linarith [show 6 * q ^ 12 * (3 * q ^ 11) = 18 * q ^ 23 by ring]
  have hsq_ub : (chiC6_6 q) ^ 2 ≤ 2401 * q ^ 22 := by
    have h1 : (chiC6_6 q) ^ 2 ≤ (49 * q ^ 11) ^ 2 := by nlinarith
    linarith [show (49 * q ^ 11) ^ 2 = 2401 * q ^ 22 by ring]
  have hCq : 134 * (C : ℤ) + 1 ≤ q := by
    change 134 * (C : ℤ) + 1 ≤ (Fintype.card (ZMod p) : ℤ)
    rw [hcard]; exact_mod_cast hpC
  have hstrict : (C : ℤ) * (chiC6_6 q) ^ 2 < chiC5_6 q * chiC7_6 q := by
    have hC0 : (0 : ℤ) ≤ (C : ℤ) := Nat.cast_nonneg C
    have h1 : (C : ℤ) * (chiC6_6 q) ^ 2 ≤ (C : ℤ) * (2401 * q ^ 22) :=
      mul_le_mul_of_nonneg_left hsq_ub hC0
    have h2 : (C : ℤ) * 2401 < 18 * q := by linarith
    have h3 : (C : ℤ) * (2401 * q ^ 22) < 18 * q ^ 23 := by
      have : (C : ℤ) * (2401 * q ^ 22) = ((C : ℤ) * 2401) * q ^ 22 := by ring
      have : 18 * q ^ 23 = (18 * q) * q ^ 22 := by ring
      nlinarith
    linarith
  refine ⟨Ground (ZMod p) p, inferInstance, inferInstance, G4 (ZMod p) p,
    hcard_ground, G4_isSimple (ZMod p) p, G4_isThreeConnected (ZMod p) p hq4,
    G4_rank_eq_four (ZMod p) p hq4, halt.1, halt.2, ?_⟩
  have h1 := hsc.2.1
  have h2 := hsc.2.2.1
  have h3 := hsc.2.2.2.1
  have hmul : 36 * ((C : ℤ) * ((G4 (ZMod p) p).chi2DiagPoly.coeff 2) ^ 2) <
      36 * ((G4 (ZMod p) p).chi2DiagPoly.coeff 1 * (G4 (ZMod p) p).chi2DiagPoly.coeff 3) := by
    have hL : 36 * ((C : ℤ) * ((G4 (ZMod p) p).chi2DiagPoly.coeff 2) ^ 2) =
        (C : ℤ) * (6 * (G4 (ZMod p) p).chi2DiagPoly.coeff 2) ^ 2 := by ring
    have hR : 36 * ((G4 (ZMod p) p).chi2DiagPoly.coeff 1 * (G4 (ZMod p) p).chi2DiagPoly.coeff 3) =
        (-(6 * (G4 (ZMod p) p).chi2DiagPoly.coeff 3)) * (-(6 * (G4 (ZMod p) p).chi2DiagPoly.coeff 1)) := by ring
    rw [hL, hR, h1, h2, h3]
    simpa [neg_neg] using hstrict
  linarith

/-- **Main Theorem 3 (Failure in Every Rank `r ≥ 4`):**
Witnessed by the simple rank-`r` coloop lift `G_{4, 6, p} ⊕ U_{r-4, r-4}`. -/
theorem exists_simple_rank_ge_four_chi2_not_logConcave :
    ∀ r : ℕ, 4 ≤ r → ∀ C : ℕ,
      ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (M : FinMatroid α),
        M.IsSimple ∧ M.rank = r ∧
        (∀ k ≤ 2 * r, 0 < (-1 : ℤ) ^ k * M.chi2DiagPoly.coeff k) ∧
        (∀ k, 2 * r < k → M.chi2DiagPoly.coeff k = 0) ∧
        (C : ℤ) * (M.chi2DiagPoly.coeff 2) ^ 2 <
          M.chi2DiagPoly.coeff 1 * M.chi2DiagPoly.coeff 3 := by
  intro r hr C
  let k : ℕ := r - 4
  have hrk : 4 + k = r := by omega
  let B : ℕ := 49 + 11 * k + 3 * k * (k + 1)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 26 (C * B ^ 2 + 1))
  have : Fact p.Prime := ⟨hp_prime⟩
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hp26 : 26 ≤ p := le_trans (le_max_left _ _) hp_ge
  have hpCB : C * B ^ 2 + 1 ≤ p := le_trans (le_max_right _ _) hp_ge
  have hq4 : 4 ≤ Fintype.card (ZMod p) := by rw [hcard]; omega
  have hq26 : (26 : ℤ) ≤ (Fintype.card (ZMod p) : ℤ) := by rw [hcard]; exact_mod_cast hp26
  let M₁ := G4 (ZMod p) p
  let M₂ := boolMatroid k
  let M := directSum M₁ M₂
  have hMS : M.IsSimple := directSum_isSimple (G4_isSimple (ZMod p) p) (boolMatroid_isSimple k)
  have hMr : M.rank = r := by
    rw [directSum_rank, G4_rank_eq_four (ZMod p) p hq4, boolMatroid_rank]; omega
  have hPalt := G4_chi2_sign_alt (ZMod p) p hq4
  have hQalt := pow_trinomial_alt k
  have hMpoly : M.chi2DiagPoly = M₁.chi2DiagPoly * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ k := by
    rw [chi2DiagPoly_directSum, chi2DiagPoly_boolMatroid]
  have hMalt := mul_strict_alt hPalt.1 hPalt.2 hQalt.1 hQalt.2
  rw [show 8 + 2 * k = 2 * r by omega] at hMalt
  rw [← hMpoly] at hMalt
  -- Apply the opaque polynomial Turán inequality to `M.chi2DiagPoly = P * Q`
  have hQlow := pow_trinomial_low_coeffs k
  rcases hQlow with ⟨hQ0, hQ1, hQ2⟩
  have hsc := G4_chi2_coeffs_scaled (ZMod p) p hq4
  dsimp only at hsc
  have hP0 : (G4 (ZMod p) p).chi2DiagPoly.coeff 0 = 1 := by
    have := hsc.1; unfold chiC8_6 at this; omega
  have hQ3 : ((Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℤ) ^ k).coeff 3 ≤ 0 := by
    by_cases h3 : 3 ≤ 2 * k
    · have h := hQalt.1 3 h3
      norm_num at h
      linarith
    · rw [hQalt.2 3 (by omega)]
  have hPQ2_nn : 0 ≤ (M₁.chi2DiagPoly * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ k).coeff 2 := by
    have h := hMalt.1 2 (by omega)
    rw [hMpoly] at h
    norm_num at h
    linarith
  have hCBq : (C : ℤ) * (49 + 11 * (k : ℤ) + 3 * (k : ℤ) * ((k : ℤ) + 1)) ^ 2 + 1 ≤
      (Fintype.card (ZMod p) : ℤ) := by
    rw [hcard]
    have hcast : (C : ℤ) * (B : ℤ) ^ 2 + 1 ≤ (p : ℤ) := by exact_mod_cast hpCB
    have hB_eq : (B : ℤ) = 49 + 11 * (k : ℤ) + 3 * (k : ℤ) * ((k : ℤ) + 1) := by
      dsimp only [B]; push_cast; ring
    rwa [hB_eq] at hcast
  refine ⟨Ground (ZMod p) p ⊕ Fin k, inferInstance, inferInstance, M, hMS, hMr,
    hMalt.1, hMalt.2, ?_⟩
  rw [hMpoly]
  exact poly_mul_turan_ineq (G4 (ZMod p) p).chi2DiagPoly
    ((Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℤ) ^ k)
    (Fintype.card (ZMod p) : ℤ) k C hq26 hCBq hP0 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1
    hQ0 hQ1 hQ2 hQ3 hPQ2_nn

end LwwConj47
