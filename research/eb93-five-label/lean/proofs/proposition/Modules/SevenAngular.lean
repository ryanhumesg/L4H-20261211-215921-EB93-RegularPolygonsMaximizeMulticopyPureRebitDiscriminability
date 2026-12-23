import SixAngularBounds

open Set

namespace EB93

noncomputable def sevenHigh : ℝ := Real.pi-4*(2/5)
noncomputable def sevenBump (x : ℝ) : ℝ :=
  angularResidual 7 x sixMean - (9/10)*(x-sixMean)^2

private theorem seven_slope_bounds :
    (1153:ℝ)/1000 ≤ -angularSlope 7 sixMean ∧ -angularSlope 7 sixMean ≤ 1155/1000 := by
  obtain ⟨hl,hu,_,_⟩ := sixCosBounds
  have hp : 0 ≤ pentagonCos := by linarith only [hl]
  have hsqL := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤80901/100000) hl 2
  have hsqU := pow_le_pow_left₀ hp hu 2
  have hs : 0 ≤ Real.sin sixMean :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by unfold sixMean; positivity)
      (by unfold sixMean; linarith only [Real.pi_pos])
  have he : Real.sin sixMean ^ 2 = 1-pentagonCos^2 := by
    change Real.sin sixMean ^ 2 = 1-Real.cos sixMean^2
    linarith only [Real.sin_sq_add_cos_sq sixMean]
  have hsinL : (58777:ℝ)/100000 ≤ Real.sin sixMean := by
    have h := Real.sqrt_le_sqrt (show ((58777:ℝ)/100000)^2 ≤ Real.sin sixMean^2 by
      rw [he]; linarith only [hsqU])
    simpa [Real.sqrt_sq hs, Real.sqrt_sq (by norm_num : (0:ℝ)≤58777/100000)] using h
  have hsinU : Real.sin sixMean ≤ (58780:ℝ)/100000 := by
    have h := Real.sqrt_le_sqrt (show Real.sin sixMean^2 ≤ ((58780:ℝ)/100000)^2 by
      rw [he]; linarith only [hsqL])
    simpa [Real.sqrt_sq hs, Real.sqrt_sq (by norm_num : (0:ℝ)≤58780/100000)] using h
  have hL := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤80901/100000) hl 6)
    hsinL (by norm_num) (pow_nonneg hp 6)
  have hU := mul_le_mul (pow_le_pow_left₀ hp hu 6) hsinU hs (by norm_num)
  change (1153:ℝ)/1000 ≤ -(-(7:ℝ)*pentagonCos^6*Real.sin sixMean) ∧
    -(-(7:ℝ)*pentagonCos^6*Real.sin sixMean) ≤ 1155/1000
  exact ⟨by linarith only [hL],by linarith only [hU]⟩

private theorem seven_mean_power_upper : angularPower 7 sixMean ≤ (227:ℝ)/1000 := by
  obtain ⟨hl,hu,_,_⟩ := sixCosBounds
  have hp : 0 ≤ pentagonCos := by linarith only [hl]
  exact (pow_le_pow_left₀ hp hu 7).trans (by norm_num)

theorem seven_low_endpoint : 0 ≤ sevenBump (2/5) := by
  obtain ⟨hmL,hmU,_,_⟩ := sixAngleBounds
  have hc : (921:ℝ)/1000 ≤ Real.cos (2/5) :=
    (by norm_num : (921:ℝ)/1000 ≤ 1-(2/5)^2/2+(2/5)^4/24-(2/5)^6/720).trans
      (cosine_taylor_lower (by norm_num))
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 921/1000) hc 7
  have hΔ : sixMean-2/5 ≤ (2284:ℝ)/10000 := by linarith only [hmU]
  have hΔ₀ : 0 ≤ sixMean-2/5 := by linarith only [hmL]
  have hmul := mul_le_mul seven_slope_bounds.2 hΔ hΔ₀ (by norm_num : (0:ℝ) ≤ 1155/1000)
  have hsq := pow_le_pow_left₀ hΔ₀ hΔ 2
  unfold sevenBump angularResidual
  change 0 ≤ Real.cos (2/5)^7 - angularPower 7 sixMean -
    angularSlope 7 sixMean*(2/5-sixMean) - (9/10)*(2/5-sixMean)^2
  nlinarith only [hp,hmul,hsq,seven_mean_power_upper]

theorem seven_high_lt_half : sevenHigh ≤ Real.pi/2 := by
  unfold sevenHigh
  linarith only [Real.pi_lt_d20]

theorem seven_high_endpoint : 0 ≤ sevenBump sevenHigh := by
  obtain ⟨hmL,hmU,_,_⟩ := sixAngleBounds
  have hΔ : (9131:ℝ)/10000 ≤ sevenHigh-sixMean := by
    unfold sevenHigh
    linarith only [Real.pi_gt_d20,hmU]
  have hΔU : sevenHigh-sixMean ≤ (9133:ℝ)/10000 := by
    unfold sevenHigh
    linarith only [Real.pi_lt_d20,hmL]
  have hΔ₀ : 0 ≤ sevenHigh-sixMean := by linarith only [hΔ]
  have hmul := mul_le_mul seven_slope_bounds.1 hΔ (by norm_num : (0:ℝ)≤9131/10000)
    (show 0 ≤ -angularSlope 7 sixMean by linarith only [seven_slope_bounds.1])
  have hsq := pow_le_pow_left₀ hΔ₀ hΔU 2
  have hp : 0 ≤ angularPower 7 sevenHigh := by
    unfold angularPower
    exact pow_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by unfold sevenHigh; linarith only [Real.pi_gt_d20]) seven_high_lt_half) 7
  unfold sevenBump angularResidual
  nlinarith only [hp,hmul,hsq,seven_mean_power_upper]

theorem seven_curvature_center : 9/5 ≤ angularCurvature 7 sixMean := by
  obtain ⟨hl,hu,_,_⟩ := sixCosBounds
  have hp : 0 ≤ pentagonCos := by linarith only [hl]
  have h₅ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 80901/100000) hl 5
  have h₂ := pow_le_pow_left₀ hp hu 2
  have hsin : Real.sin sixMean^2 = 1-pentagonCos^2 := by
    change Real.sin sixMean^2 = 1-Real.cos sixMean^2
    linarith only [Real.sin_sq_add_cos_sq sixMean]
  have hf : 6-7*((80902:ℝ)/100000)^2 ≤ 7*Real.sin sixMean^2-1 := by
    rw [hsin]
    linarith only [h₂]
  have h := mul_le_mul h₅ hf (by norm_num) (pow_nonneg hp 5)
  change 9/5 ≤ 7*pentagonCos^5*(7*Real.sin sixMean^2-1)
  linarith only [h]

end EB93
