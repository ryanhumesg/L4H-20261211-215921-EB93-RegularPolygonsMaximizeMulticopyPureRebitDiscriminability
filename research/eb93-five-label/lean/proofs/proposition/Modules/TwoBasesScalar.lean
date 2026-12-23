import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace EB93

noncomputable def modeRoot (s : ℝ) : ℝ :=
  Real.sqrt (2 + 2 * Real.sqrt (1 - s^2))

/-- The cross-Gram singular values for even copy counts are the sum and
absolute difference of the two powered overlaps. -/
noncomputable def evenScore (a b : ℝ) : ℝ :=
  (modeRoot (a + b) + modeRoot (a - b))^2 / 16

/-- The cross-Gram singular values for odd (k=2m+1) coincide. -/
noncomputable def oddScore (a b : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - (a + b))) / 2

private theorem midpoint_pow_le (m : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2 * (1 / 2 : ℝ)^m ≤ x^m + (1 - x)^m := by
  have h : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (1 - x))^m ≤
      (1 / 2 : ℝ) • (x^m) + (1 / 2 : ℝ) • ((1 - x)^m) :=
    (convexOn_pow (𝕜 := ℝ) m).2 hx (sub_nonneg.mpr hx')
      (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * x + 1 / 2 * (1 - x) = (1 / 2 : ℝ) by ring] at h
  linarith only [h]

private theorem sum_pow_le_one (m : ℕ) (hm : m ≠ 0) (x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) : x^m + (1 - x)^m ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) : y^(m + 1) ≤ y := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ (n := m) hy hy') hy
  change x^(m + 1) + (1 - x)^(m + 1) ≤ 1
  linarith only [h x hx hx', h (1 - x) (sub_nonneg.mpr hx') (by linarith only [hx])]

theorem evenScore_le_balanced (m : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    evenScore (x^m) ((1-x)^m) ≤ evenScore ((1/2)^m) ((1/2)^m) := by
  let s : ℝ := x^m + (1 - x)^m
  let t : ℝ := 2 * (1 / 2 : ℝ)^m
  have hst : t ≤ s := midpoint_pow_le m x hx hx'
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hsq : t^2 ≤ s^2 := by exact pow_le_pow_left₀ ht hst 2
  have h₁ : Real.sqrt (1 - s^2) ≤ Real.sqrt (1 - t^2) :=
    Real.sqrt_le_sqrt (sub_le_sub_left hsq 1)
  have h₂ : Real.sqrt (1 - (x^m - (1-x)^m)^2) ≤ 1 := by
    simpa only [Real.sqrt_one] using
      (Real.sqrt_le_sqrt (show 1 - (x^m - (1-x)^m)^2 ≤ 1 from
        sub_le_self 1 (sq_nonneg _)))
  have hb : (1 / 2 : ℝ)^m + (1 / 2 : ℝ)^m = t := by dsimp [t]; ring
  unfold evenScore
  rw [hb, sub_self]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  apply add_le_add
  · exact Real.sqrt_le_sqrt (by linarith only [h₁])
  · simp only [modeRoot, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith only [h₂])

theorem oddScore_le_balanced (m : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    oddScore (x^m) ((1-x)^m) ≤ oddScore ((1/2)^m) ((1/2)^m) := by
  have h : (1 / 2 : ℝ)^m + (1 / 2 : ℝ)^m ≤ x^m + (1 - x)^m := by
    linarith only [midpoint_pow_le m x hx hx']
  have h' := Real.sqrt_le_sqrt (sub_le_sub_left h 1)
  unfold oddScore
  linarith only [h']

theorem evenGram_domain (m : ℕ) (hm : m ≠ 0) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x^m + (1-x)^m ≤ 1 := sum_pow_le_one m hm x hx hx'

theorem square_four_copy_score :
    evenScore ((1 / 2 : ℝ)^2) ((1 / 2 : ℝ)^2) =
      (2 + Real.sqrt (2 + Real.sqrt 3))^2 / 16 := by
  have h₄ : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h : 2 * (Real.sqrt 3 / Real.sqrt 4) = Real.sqrt 3 := by rw [h₄]; ring
  unfold evenScore modeRoot
  norm_num
  rw [h, h₄, add_comm]


end EB93
