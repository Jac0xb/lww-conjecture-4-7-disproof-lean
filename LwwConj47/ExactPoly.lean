module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Exact Polynomial Formulas for `χ_{G_{4,6,q}}^2(t, t)` and Monotonicity Proof for `q ≥ 26`

1. Defines exact integer Gaussian binomials (`t1, t2, N1, N2, N3`) and `6`-scaled flag `f`-vector
   polynomials `f1_6 .. f123_6` for `G_{4, 6, q}`.
2. Defines the exact `6`-scaled unsigned coefficients `chiC0_6 .. chiC8_6` of `χ_{G_{4,6,q}}^2(t, t)`.
3. Proves:
   - `chiC_6_pos`: all nine coefficients `chiC0_6 q .. chiC8_6 q` are strictly positive for `q ≥ 4`.
   - `turan36_pos_of_ge_26`: `chiC5_6 q * chiC7_6 q - (chiC6_6 q)^2 > 0` for every integer `q ≥ 26`.
   - Sharp asymptotic bounds `6 q^{12} ≤ chiC5_6 q`, `3 q^{11} ≤ chiC7_6 q ≤ 11 q^{11}`,
     `chiC6_6 q ≤ 49 q^{11}` for `q ≥ 26`.
-/

@[expose] public section

namespace LwwConj47.ExactPoly

/-! ### 1. Exact `6`-Scaled Flag Polynomials for `G_{4, 6, q}` -/

def t1 (q : ℤ) : ℤ := q + 1
def t2 (q : ℤ) : ℤ := q ^ 2 + q + 1
def N1 (q : ℤ) : ℤ := 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5
def N2 (q : ℤ) : ℤ :=
  1 + q + 2 * q ^ 2 + 2 * q ^ 3 + 3 * q ^ 4 + 2 * q ^ 5 + 2 * q ^ 6 + q ^ 7 + q ^ 8
def N3 (q : ℤ) : ℤ :=
  1 + q + 2 * q ^ 2 + 3 * q ^ 3 + 3 * q ^ 4 + 3 * q ^ 5 + 3 * q ^ 6 + 2 * q ^ 7 + q ^ 8 + q ^ 9

def m0 (q : ℤ) : ℤ := q ^ 3
def c2_6 (q : ℤ) : ℤ := 3 * m0 q * (m0 q - 1)
def c3_6 (q : ℤ) : ℤ := m0 q * (m0 q - 1) * (m0 q - 2)

def f1_6 (q : ℤ) : ℤ := 6 * (N1 q + m0 q)
def f2_6 (q : ℤ) : ℤ := 6 * (N2 q + m0 q * N1 q) + c2_6 q
def f12_6 (q : ℤ) : ℤ := 6 * (N2 q * t1 q + 2 * m0 q * N1 q) + 2 * c2_6 q

def cB_6 (q : ℤ) : ℤ := 6 * q ^ 9
def cN_6 (q : ℤ) : ℤ := 6 * (N3 q - q ^ 9)
def cP1e_6 (q : ℤ) : ℤ := 6 * (m0 q * N2 q - q ^ 9 * t2 q)
def cB3_6 (q : ℤ) : ℤ := N1 q * c2_6 q + c3_6 q

def f3_6 (q : ℤ) : ℤ := cB_6 q + cN_6 q + cP1e_6 q + cB3_6 q
def f13_6 (q : ℤ) : ℤ := cB_6 q * (t2 q + 1) + cN_6 q * t2 q + cP1e_6 q * (t1 q + 1) + cB3_6 q * 3
def f23_6 (q : ℤ) : ℤ := cB_6 q * (t2 q + t2 q) + cN_6 q * t2 q + cP1e_6 q * (1 + t1 q) + cB3_6 q * 3
def f123_6 (q : ℤ) : ℤ :=
  cB_6 q * (t2 q * t1 q + 2 * t2 q) + cN_6 q * (t2 q * t1 q) + cP1e_6 q * (t1 q + 2 * t1 q) + cB3_6 q * 6

/-! ### 2. Exact `6`-Scaled Unsigned Coefficients `chiC0_6 .. chiC8_6` of `χ_{G_{4,6,q}}^2(t, t)` -/

def chiC0_6 (_q : ℤ) : ℤ := 6
def chiC1_6 (q : ℤ) : ℤ := f1_6 q
def chiC2_6 (q : ℤ) : ℤ := f12_6 q - f2_6 q + f1_6 q
def chiC3_6 (q : ℤ) : ℤ := f123_6 q - f23_6 q - f13_6 q + f3_6 q + f12_6 q
def chiC4_6 (q : ℤ) : ℤ :=
  2 * f123_6 q - f23_6 q - 2 * f13_6 q + f3_6 q - f12_6 q + 2 * f2_6 q + f1_6 q - 6
def chiC5_6 (q : ℤ) : ℤ := f123_6 q - f13_6 q + f23_6 q - f12_6 q + f1_6 q
def chiC6_6 (q : ℤ) : ℤ := f3_6 q + f23_6 q - f2_6 q
def chiC7_6 (q : ℤ) : ℤ := f3_6 q
def chiC8_6 (_q : ℤ) : ℤ := 6

lemma chiC5_6_eq (q : ℤ) :
    chiC5_6 q =
      6 * q ^ 12 + 54 * q ^ 11 + 90 * q ^ 10 + 144 * q ^ 9 + 150 * q ^ 8 + 162 * q ^ 7 +
      120 * q ^ 6 + 102 * q ^ 5 + 66 * q ^ 4 + 54 * q ^ 3 + 24 * q ^ 2 + 12 * q + 6 := by
  unfold chiC5_6 f1_6 f12_6 f13_6 f23_6 f123_6 cB_6 cN_6 cP1e_6 cB3_6 c2_6 c3_6 m0 t1 t2 N1 N2 N3
  ring

lemma chiC6_6_eq (q : ℤ) :
    chiC6_6 q =
      24 * q ^ 11 + 36 * q ^ 10 + 82 * q ^ 9 + 84 * q ^ 8 + 114 * q ^ 7 + 87 * q ^ 6 +
      84 * q ^ 5 + 54 * q ^ 4 + 53 * q ^ 3 + 24 * q ^ 2 + 12 * q + 6 := by
  unfold chiC6_6 f2_6 f3_6 f23_6 cB_6 cN_6 cP1e_6 cB3_6 c2_6 c3_6 m0 t1 t2 N1 N2 N3
  ring

lemma chiC7_6_eq (q : ℤ) :
    chiC7_6 q =
      3 * q ^ 11 + 3 * q ^ 10 + 16 * q ^ 9 + 18 * q ^ 8 + 30 * q ^ 7 + 27 * q ^ 6 +
      27 * q ^ 5 + 21 * q ^ 4 + 23 * q ^ 3 + 12 * q ^ 2 + 6 * q + 6 := by
  unfold chiC7_6 f3_6 cB_6 cN_6 cP1e_6 cB3_6 c2_6 c3_6 m0 t2 N1 N2 N3
  ring

lemma turan36_eq (q : ℤ) :
    chiC5_6 q * chiC7_6 q - (chiC6_6 q) ^ 2 =
      18 * q ^ 23 - 396 * q ^ 22 - 1200 * q ^ 21 - 3558 * q ^ 20 - 6462 * q ^ 19 -
      11602 * q ^ 18 - 16002 * q ^ 17 - 21756 * q ^ 16 - 24630 * q ^ 15 - 27666 * q ^ 14 -
      26844 * q ^ 13 - 26053 * q ^ 12 - 22092 * q ^ 11 - 18720 * q ^ 10 - 13884 * q ^ 9 -
      10122 * q ^ 8 - 6492 * q ^ 7 - 4105 * q ^ 6 - 2226 * q ^ 5 - 1086 * q ^ 4 -
      462 * q ^ 3 - 144 * q ^ 2 - 36 * q := by
  rw [chiC5_6_eq, chiC6_6_eq, chiC7_6_eq]
  ring

/-! ### 3. Positivity of All Nine Coefficients for `q ≥ 4` -/

lemma chiC_6_pos (q : ℤ) (hq : 4 ≤ q) :
    0 < chiC0_6 q ∧ 0 < chiC1_6 q ∧ 0 < chiC2_6 q ∧ 0 < chiC3_6 q ∧ 0 < chiC4_6 q ∧
    0 < chiC5_6 q ∧ 0 < chiC6_6 q ∧ 0 < chiC7_6 q ∧ 0 < chiC8_6 q := by
  have hq0 : 0 ≤ q := by omega
  have hq3 : (64 : ℤ) ≤ q ^ 3 := by
    have h := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 4) hq 3
    norm_num at h
    exact h
  have hqm1 : 0 < q ^ 3 - 1 := by omega
  have hqm2 : 0 < q ^ 3 - 2 := by omega
  have hcB : 0 < cB_6 q := by unfold cB_6; positivity
  have hcN : 0 < cN_6 q := by
    have h : cN_6 q = 6 * (1 + q + 2 * q ^ 2 + 3 * q ^ 3 + 3 * q ^ 4 + 3 * q ^ 5 +
        3 * q ^ 6 + 2 * q ^ 7 + q ^ 8) := by unfold cN_6 N3; ring
    rw [h]; positivity
  have hcP : 0 < cP1e_6 q := by
    have h : cP1e_6 q = 6 * (q ^ 3 + q ^ 4 + 2 * q ^ 5 + 2 * q ^ 6 + 3 * q ^ 7 +
        2 * q ^ 8 + q ^ 9) := by unfold cP1e_6 m0 N2 t2; ring
    rw [h]; positivity
  have hcB3 : 0 < cB3_6 q := by
    unfold cB3_6 c2_6 c3_6 m0 N1
    positivity
  refine ⟨by unfold chiC0_6; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by unfold chiC8_6; decide⟩
  · unfold chiC1_6 f1_6 N1 m0; positivity
  · have h : chiC2_6 q = 6 * (N2 q * q + m0 q * N1 q + N1 q + m0 q) + c2_6 q := by
      unfold chiC2_6 f1_6 f2_6 f12_6 t1; ring
    rw [h]; unfold c2_6 m0 N1 N2; positivity
  · have h : chiC3_6 q =
        cB_6 q * (q ^ 3 + q ^ 2 + q) + cN_6 q * q ^ 3 + cP1e_6 q * q + cB3_6 q + f12_6 q := by
      unfold chiC3_6 f3_6 f13_6 f23_6 f123_6 t1 t2; ring
    rw [h]; unfold f12_6 c2_6 m0 t1 N1 N2; positivity
  · have h : chiC4_6 q =
        cB_6 q * (2 * q ^ 3 + 4 * q ^ 2 + 4 * q) + cN_6 q * (2 * q ^ 3 + q ^ 2 + q) +
        cP1e_6 q * (3 * q) + cB3_6 q * 4 +
        6 * (q ^ 9 + 2 * q ^ 8 + 2 * q ^ 7 + 2 * q ^ 6 + q ^ 5 + 2 * q ^ 4 + q ^ 3 + q ^ 2 + 1) +
        6 * (q + q ^ 2 + 2 * q ^ 3 + q ^ 4 + q ^ 5) := by
      unfold chiC4_6 f1_6 f2_6 f12_6 f3_6 f13_6 f23_6 f123_6 cB_6 cN_6 cP1e_6 cB3_6
        c2_6 c3_6 m0 t1 t2 N1 N2 N3
      ring
    rw [h]; positivity
  · rw [chiC5_6_eq]; positivity
  · rw [chiC6_6_eq]; positivity
  · rw [chiC7_6_eq]; positivity

/-! ### 4. Monotonicity Proof of `c5 * c7 > c6^2` for Every Integer `q ≥ 26` -/

private lemma turan36_at_26 :
    0 < chiC5_6 26 * chiC7_6 26 - (chiC6_6 26) ^ 2 := by
  rw [turan36_eq]
  norm_num

/-- For every integer `q ≥ 26`, `chiC6_6 q ^ 2 < chiC5_6 q * chiC7_6 q` (i.e. `c_6^2 < c_5 * c_7`). -/
theorem turan36_pos_of_ge_26 (q : ℤ) (hq : 26 ≤ q) :
    0 < chiC5_6 q * chiC7_6 q - (chiC6_6 q) ^ 2 := by
  have h26 := turan36_at_26
  have hq0 : 0 ≤ q := by omega
  have hp : ∀ k : ℕ, (0 : ℤ) ≤ q ^ k - 26 ^ k := fun k =>
    sub_nonneg.mpr (pow_le_pow_left₀ (by decide) hq k)
  have hdiff :
      (26 : ℤ) ^ 23 * (chiC5_6 q * chiC7_6 q - (chiC6_6 q) ^ 2) -
        q ^ 23 * (chiC5_6 26 * chiC7_6 26 - (chiC6_6 26) ^ 2) =
      396 * q ^ 22 * 26 ^ 22 * (q ^ 1 - 26 ^ 1) +
      1200 * q ^ 21 * 26 ^ 21 * (q ^ 2 - 26 ^ 2) +
      3558 * q ^ 20 * 26 ^ 20 * (q ^ 3 - 26 ^ 3) +
      6462 * q ^ 19 * 26 ^ 19 * (q ^ 4 - 26 ^ 4) +
      11602 * q ^ 18 * 26 ^ 18 * (q ^ 5 - 26 ^ 5) +
      16002 * q ^ 17 * 26 ^ 17 * (q ^ 6 - 26 ^ 6) +
      21756 * q ^ 16 * 26 ^ 16 * (q ^ 7 - 26 ^ 7) +
      24630 * q ^ 15 * 26 ^ 15 * (q ^ 8 - 26 ^ 8) +
      27666 * q ^ 14 * 26 ^ 14 * (q ^ 9 - 26 ^ 9) +
      26844 * q ^ 13 * 26 ^ 13 * (q ^ 10 - 26 ^ 10) +
      26053 * q ^ 12 * 26 ^ 12 * (q ^ 11 - 26 ^ 11) +
      22092 * q ^ 11 * 26 ^ 11 * (q ^ 12 - 26 ^ 12) +
      18720 * q ^ 10 * 26 ^ 10 * (q ^ 13 - 26 ^ 13) +
      13884 * q ^ 9 * 26 ^ 9 * (q ^ 14 - 26 ^ 14) +
      10122 * q ^ 8 * 26 ^ 8 * (q ^ 15 - 26 ^ 15) +
      6492 * q ^ 7 * 26 ^ 7 * (q ^ 16 - 26 ^ 16) +
      4105 * q ^ 6 * 26 ^ 6 * (q ^ 17 - 26 ^ 17) +
      2226 * q ^ 5 * 26 ^ 5 * (q ^ 18 - 26 ^ 18) +
      1086 * q ^ 4 * 26 ^ 4 * (q ^ 19 - 26 ^ 19) +
      462 * q ^ 3 * 26 ^ 3 * (q ^ 20 - 26 ^ 20) +
      144 * q ^ 2 * 26 ^ 2 * (q ^ 21 - 26 ^ 21) +
      36 * q ^ 1 * 26 ^ 1 * (q ^ 22 - 26 ^ 22) := by
    rw [turan36_eq q, turan36_eq 26]
    ring
  have hnonneg :
      0 ≤ (26 : ℤ) ^ 23 * (chiC5_6 q * chiC7_6 q - (chiC6_6 q) ^ 2) -
        q ^ 23 * (chiC5_6 26 * chiC7_6 26 - (chiC6_6 26) ^ 2) := by
    rw [hdiff]
    have h1 := hp 1; have h2 := hp 2; have h3 := hp 3; have h4 := hp 4
    have h5 := hp 5; have h6 := hp 6; have h7 := hp 7; have h8 := hp 8
    have h9 := hp 9; have h10 := hp 10; have h11 := hp 11; have h12 := hp 12
    have h13 := hp 13; have h14 := hp 14; have h15 := hp 15; have h16 := hp 16
    have h17 := hp 17; have h18 := hp 18; have h19 := hp 19; have h20 := hp 20
    have h21 := hp 21; have h22 := hp 22
    positivity
  have hpos_rhs : 0 < q ^ 23 * (chiC5_6 26 * chiC7_6 26 - (chiC6_6 26) ^ 2) := by
    have hqp : 0 < q := by omega
    positivity
  have hmul_pos : 0 < (26 : ℤ) ^ 23 * (chiC5_6 q * chiC7_6 q - (chiC6_6 q) ^ 2) := by linarith
  nlinarith [show (0 : ℤ) < 26 ^ 23 by norm_num]

/-! ### 5. Simple Asymptotic Bounds for `C * c_6^2 < c_5 * c_7` and Rank `r ≥ 4` Lifts -/

lemma chiC5_6_ge (q : ℤ) (hq : 1 ≤ q) : 6 * q ^ 12 ≤ chiC5_6 q := by
  rw [chiC5_6_eq]
  have hq0 : 0 ≤ q := by omega
  have hrest : 0 ≤ 54 * q ^ 11 + 90 * q ^ 10 + 144 * q ^ 9 + 150 * q ^ 8 + 162 * q ^ 7 +
      120 * q ^ 6 + 102 * q ^ 5 + 66 * q ^ 4 + 54 * q ^ 3 + 24 * q ^ 2 + 12 * q + 6 := by
    positivity
  linarith

lemma chiC7_6_ge (q : ℤ) (hq : 1 ≤ q) : 3 * q ^ 11 ≤ chiC7_6 q := by
  rw [chiC7_6_eq]
  have hq0 : 0 ≤ q := by omega
  have hrest : 0 ≤ 3 * q ^ 10 + 16 * q ^ 9 + 18 * q ^ 8 + 30 * q ^ 7 + 27 * q ^ 6 +
      27 * q ^ 5 + 21 * q ^ 4 + 23 * q ^ 3 + 12 * q ^ 2 + 6 * q + 6 := by
    positivity
  linarith

lemma chiC6_6_le (q : ℤ) (hq : 26 ≤ q) : chiC6_6 q ≤ 49 * q ^ 11 := by
  rw [chiC6_6_eq]
  have hq1 : 1 ≤ q := by omega
  have hle : ∀ j : ℕ, j ≤ 10 → q ^ j ≤ q ^ 10 := fun j hj => pow_le_pow_right₀ hq1 hj
  have h0 := hle 0 (by omega); have h1 := hle 1 (by omega); have h2 := hle 2 (by omega)
  have h3 := hle 3 (by omega); have h4 := hle 4 (by omega); have h5 := hle 5 (by omega)
  have h6 := hle 6 (by omega); have h7 := hle 7 (by omega); have h8 := hle 8 (by omega)
  have h9 := hle 9 (by omega)
  have h10 : 25 * q ^ 10 ≤ 25 * q ^ 10 := le_rfl
  have hq10 : 0 ≤ q ^ 10 := by positivity
  have hstep : 636 * q ^ 10 ≤ 25 * q ^ 11 := by
    have : 25 * q ^ 11 = 25 * q * q ^ 10 := by ring
    nlinarith
  simp only [pow_zero, pow_one] at h0 h1
  linarith

lemma chiC7_6_le (q : ℤ) (hq : 26 ≤ q) : chiC7_6 q ≤ 11 * q ^ 11 := by
  rw [chiC7_6_eq]
  have hq1 : 1 ≤ q := by omega
  have hle : ∀ j : ℕ, j ≤ 10 → q ^ j ≤ q ^ 10 := fun j hj => pow_le_pow_right₀ hq1 hj
  have h0 := hle 0 (by omega); have h1 := hle 1 (by omega); have h2 := hle 2 (by omega)
  have h3 := hle 3 (by omega); have h4 := hle 4 (by omega); have h5 := hle 5 (by omega)
  have h6 := hle 6 (by omega); have h7 := hle 7 (by omega); have h8 := hle 8 (by omega)
  have h9 := hle 9 (by omega)
  have hq10 : 0 ≤ q ^ 10 := by positivity
  have hstep : 189 * q ^ 10 ≤ 8 * q ^ 11 := by
    have : 8 * q ^ 11 = 8 * q * q ^ 10 := by ring
    nlinarith
  simp only [pow_zero, pow_one] at h0 h1
  linarith

end LwwConj47.ExactPoly
