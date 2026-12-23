import FiveNear

open Set

namespace EB93

/-- This sharp curvature cap holds on the entire real line. -/
theorem six_curvature_cap (x : ℝ) : angularCurvature 6 x ≤ 250/81 := by
  let s := Real.cos x^2
  have hs : 0 ≤ s := sq_nonneg _
  have he : angularCurvature 6 x = 30*s^2-36*s^3 := by
    unfold angularCurvature
    dsimp only [s]
    norm_num
    linear_combination (norm := ring) (36*Real.cos x^4) * (Real.sin_sq_add_cos_sq x)
  rw [he]
  have h := mul_nonneg (sq_nonneg (s-5/9)) (show 0 ≤ 36*s+10 by linarith only [hs])
  nlinarith only [h]

theorem six_pair_residual_global (x y : ℝ) :
    angularResidual 6 x y ≤ (125/81)*(x-y)^2 := by
  let a := min x y
  let b := max x y
  apply angular_quadratic_upper_of_curvature 6 (by decide) (a := a) (b := b)
    ⟨min_le_right _ _, le_max_right _ _⟩
  · intro z _
    have h := six_curvature_cap z
    linarith only [h]
  · exact ⟨min_le_left _ _, le_max_left _ _⟩

theorem six_comparison_of_single_residual (g : Fin 5 → ℝ)
    (h : ∑ i,g i = Real.pi)
    (hs : ∀ i, (9/10 : ℝ)*(g i-Real.pi/5)^2 ≤ angularResidual 6 (g i) (Real.pi/5)) :
    angularPower 6 (Real.pi/5) ≤ gapMean 6 g ∧
      (11/50) * (pairMean 6 g-angularPower 6 (2*(Real.pi/5))) ≤
      gapMean 6 g-angularPower 6 (Real.pi/5) := by
  apply five_residual_comparison 6 g (m := Real.pi/5) (A := 9/10) (B := 125/81) (r := 11/50)
    (by rw [h]; ring) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs
  intro i
  exact six_pair_residual_global _ _

end EB93
