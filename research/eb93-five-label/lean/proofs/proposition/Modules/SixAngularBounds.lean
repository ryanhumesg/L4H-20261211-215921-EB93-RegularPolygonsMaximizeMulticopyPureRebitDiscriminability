import SixPairResidual
import Mathlib.Analysis.Real.Pi.Bounds

open Set

namespace EB93

noncomputable def sixMean : ℝ := Real.pi/5
noncomputable def sixHigh : ℝ := Real.pi-4*(39/100)
noncomputable def sixBump (x : ℝ) : ℝ :=
  angularResidual 6 x sixMean - (9/10)*(x-sixMean)^2

theorem sixAngleBounds :
    (6283:ℝ)/10000 < sixMean ∧ sixMean < 6284/10000 ∧
      (15815:ℝ)/10000 < sixHigh ∧ sixHigh < 15816/10000 := by
  unfold sixMean sixHigh
  exact ⟨by linarith only [Real.pi_gt_d20],by linarith only [Real.pi_lt_d20],
    by linarith only [Real.pi_gt_d20],by linarith only [Real.pi_lt_d20]⟩

theorem cosine_taylor_lower {x : ℝ} (hx : 0 ≤ x) :
    1 - x^2/2 + x^4/24 - x^6/720 ≤ Real.cos x := by
  have hg (z : ℝ) : HasDerivAt (fun y : ℝ => 1-y^2/2+y^4/24-Real.cos y)
      (-z+z^3/6+Real.sin z) z := by
    have h := (((((hasDerivAt_id z).pow 2).div_const 2).const_sub 1).add
      (((hasDerivAt_id z).pow 4).div_const 24)).sub (Real.hasDerivAt_cos z)
    convert h using 1
    · rfl
    · norm_num; ring
  have hg' : MonotoneOn (fun y : ℝ => 1-y^2/2+y^4/24-Real.cos y) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun z _ => (hg z).continuousAt.continuousWithinAt)
      (fun z _ => (hg z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(hg z).deriv]
    linarith only [Real.sin_ge_sub_cube (show 0 ≤ z from interior_subset hz)]
  have htop (z : ℝ) (hz : 0 ≤ z) : Real.cos z ≤ 1-z^2/2+z^4/24 := by
    have h := hg' (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show z ∈ Ici 0 from mem_Ici.mpr hz) hz
    simpa [sub_nonneg] using h
  have hf (z : ℝ) : HasDerivAt (fun y : ℝ => y-y^3/6+y^5/120-Real.sin y)
      (1-z^2/2+z^4/24-Real.cos z) z := by
    have h := (((hasDerivAt_id z).sub (((hasDerivAt_id z).pow 3).div_const 6)).add
      (((hasDerivAt_id z).pow 5).div_const 120)).sub (Real.hasDerivAt_sin z)
    convert h using 1
    · rfl
    · norm_num; ring
  have hf' : MonotoneOn (fun y : ℝ => y-y^3/6+y^5/120-Real.sin y) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun z _ => (hf z).continuousAt.continuousWithinAt)
      (fun z _ => (hf z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(hf z).deriv]
    exact sub_nonneg.mpr (htop z (interior_subset hz))
  have hs (z : ℝ) (hz : 0 ≤ z) : Real.sin z ≤ z-z^3/6+z^5/120 := by
    have h := hf' (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show z ∈ Ici 0 from mem_Ici.mpr hz) hz
    simpa [sub_nonneg] using h
  have hd (z : ℝ) : HasDerivAt
      (fun y : ℝ => Real.cos y - (1-y^2/2+y^4/24-y^6/720))
      (-Real.sin z+z-z^3/6+z^5/120) z := by
    have h := (Real.hasDerivAt_cos z).sub
      (((((hasDerivAt_id z).pow 2).div_const 2).const_sub 1).add
        (((hasDerivAt_id z).pow 4).div_const 24) |>.sub
        (((hasDerivAt_id z).pow 6).div_const 720))
    convert h using 1
    · rfl
    · norm_num; ring
  have hm : MonotoneOn (fun y : ℝ => Real.cos y - (1-y^2/2+y^4/24-y^6/720)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(hd z).deriv]
    linarith only [hs z (interior_subset hz)]
  have he := hm (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (show x ∈ Ici 0 from mem_Ici.mpr hx) hx
  simpa [sub_nonneg] using he

theorem sixCosBounds :
    (80901:ℝ)/100000 ≤ pentagonCos ∧ pentagonCos ≤ 80902/100000 ∧
    (30901:ℝ)/100000 ≤ pentagonCosTwo ∧ pentagonCosTwo ≤ 30902/100000 := by
  have hl : (223606:ℝ)/100000 ≤ Real.sqrt 5 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hu : Real.sqrt 5 ≤ (223607:ℝ)/100000 := Real.sqrt_le_iff.2 ⟨by norm_num,by norm_num⟩
  rw [pentagonCos_eq,pentagonCosTwo_eq]
  exact ⟨by linarith only [hl],by linarith only [hu],by linarith only [hl],by linarith only [hu]⟩

private theorem sixMeanSlopeBounds :
    (1222:ℝ)/1000 ≤ -angularSlope 6 sixMean ∧ -angularSlope 6 sixMean ≤ 1223/1000 := by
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
  have hL := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤80901/100000) hl 5)
    hsinL (by norm_num) (pow_nonneg hp 5)
  have hU := mul_le_mul (pow_le_pow_left₀ hp hu 5) hsinU hs (by norm_num)
  change (1222:ℝ)/1000 ≤ -(-(6:ℝ)*pentagonCos^5*Real.sin sixMean) ∧
    -(-(6:ℝ)*pentagonCos^5*Real.sin sixMean) ≤ 1223/1000
  exact ⟨by linarith only [hL],by linarith only [hU]⟩

private theorem sixMeanPowerUpper : angularPower 6 sixMean ≤ (2804:ℝ)/10000 := by
  obtain ⟨hl,hu,_,_⟩ := sixCosBounds
  have hp : 0 ≤ pentagonCos := by linarith only [hl]
  exact (pow_le_pow_left₀ hp hu 6).trans (by norm_num)

theorem six_low_endpoint : 0 ≤ sixBump (39/100) := by
  obtain ⟨hmL,hmU,_,_⟩ := sixAngleBounds
  obtain ⟨_,hT⟩ := sixMeanSlopeBounds
  have hT₀ : 0 ≤ -angularSlope 6 sixMean := by linarith only [sixMeanSlopeBounds.1]
  have hc : (9249:ℝ)/10000 ≤ Real.cos (39/100) :=
    (by norm_num : (9249:ℝ)/10000 ≤ 1-(39/100)^2/2+(39/100)^4/24-(39/100)^6/720).trans
      (cosine_taylor_lower (by norm_num))
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9249/10000) hc 6
  have hΔ : sixMean-39/100 ≤ (2384:ℝ)/10000 := by linarith only [hmU]
  have hΔ₀ : 0 ≤ sixMean-39/100 := by linarith only [hmL]
  have hmul := mul_le_mul hT hΔ hΔ₀ (by norm_num : (0:ℝ) ≤ 1223/1000)
  have hsq := pow_le_pow_left₀ hΔ₀ hΔ 2
  unfold sixBump angularResidual
  change 0 ≤ Real.cos (39/100)^6 - angularPower 6 sixMean -
    angularSlope 6 sixMean*(39/100-sixMean) - (9/10)*(39/100-sixMean)^2
  nlinarith only [hp,hmul,hsq,sixMeanPowerUpper]

theorem six_high_endpoint : 0 ≤ sixBump sixHigh := by
  obtain ⟨hmL,hmU,hHL,hHU⟩ := sixAngleBounds
  obtain ⟨hT,_⟩ := sixMeanSlopeBounds
  have hΔ : (9531:ℝ)/10000 ≤ sixHigh-sixMean := by linarith only [hHL,hmU]
  have hΔU : sixHigh-sixMean ≤ (9533:ℝ)/10000 := by linarith only [hHU,hmL]
  have hΔ₀ : 0 ≤ sixHigh-sixMean := by linarith only [hΔ]
  have hmul := mul_le_mul hT hΔ (by norm_num : (0:ℝ)≤9531/10000)
    (show 0 ≤ -angularSlope 6 sixMean by linarith only [hT])
  have hsq := pow_le_pow_left₀ hΔ₀ hΔU 2
  have hp : 0 ≤ angularPower 6 sixHigh := by unfold angularPower; positivity
  unfold sixBump angularResidual
  nlinarith only [hp,hmul,hsq,sixMeanPowerUpper]

end EB93
