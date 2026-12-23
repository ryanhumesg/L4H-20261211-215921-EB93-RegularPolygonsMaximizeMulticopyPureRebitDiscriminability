import SixAngularBounds

open Set

namespace EB93

private theorem unimodal_threshold {f : ℝ → ℝ} (hcont : Continuous f)
    {a p d m y : ℝ} (ham : a ≤ m) (hmd : m ≤ d)
    (hinc : MonotoneOn f (Icc a p)) (hdec : AntitoneOn f (Icc p d))
    (hm : y ≤ f m) :
    ∃ L R, a ≤ L ∧ L ≤ m ∧ m ≤ R ∧ R ≤ d ∧
      (∀ x ∈ Ioo a L, f x ≤ y) ∧
      (∀ x ∈ Icc L R, y ≤ f x) ∧
      (∀ x ∈ Ioo R d, f x ≤ y) := by
  let S := Icc a d ∩ f ⁻¹' Ici y
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hcont)
  have hmem : m ∈ S := ⟨⟨ham,hmd⟩,hm⟩
  obtain ⟨L,hL⟩ := hc.exists_isLeast ⟨m,hmem⟩
  obtain ⟨R,hR⟩ := hc.exists_isGreatest ⟨m,hmem⟩
  refine ⟨L,R,hL.1.1.1,hL.2 hmem,hR.2 hmem,hR.1.1.2,?_,?_,?_⟩
  · intro x hx
    by_contra! hn
    have hs : x ∈ S := ⟨⟨hx.1.le, hx.2.le.trans hL.1.1.2⟩,hn.le⟩
    exact (not_le_of_gt hx.2) (hL.2 hs)
  · intro x hx
    by_cases hp : x ≤ p
    · exact hL.1.2.trans (hinc ⟨hL.1.1.1,hx.1.trans hp⟩
        ⟨hL.1.1.1.trans hx.1,hp⟩ hx.1)
    · have hpx := le_of_not_ge hp
      exact hR.1.2.trans (hdec ⟨hpx,hx.2.trans hR.1.1.2⟩
        ⟨hpx.trans hx.2,hR.1.1.2⟩ hx.2)
  · intro x hx
    by_contra! hn
    have hs : x ∈ S := ⟨⟨hR.1.1.1.trans hx.1.le,hx.2.le⟩,hn.le⟩
    exact (not_le_of_gt hx.1) (hR.2 hs)

private noncomputable def peak : ℝ := Real.arcsin (2/3)

private theorem peak_data : 0 ≤ peak ∧ peak ≤ Real.pi/2 ∧ Real.sin peak = 2/3 := by
  unfold peak
  exact ⟨Real.arcsin_nonneg.mpr (by norm_num), Real.arcsin_le_pi_div_two _,
    Real.sin_arcsin (by norm_num) (by norm_num)⟩

private theorem six_curvature_inc : MonotoneOn (angularCurvature 6) (Icc 0 peak) := by
  obtain ⟨hp₀,hp₁,hpS⟩ := peak_data
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ => (angular_third 6 (by decide) x).continuousAt.continuousWithinAt)
    (fun x _ => (angular_third 6 (by decide) x).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx' : x ∈ Icc 0 peak := interior_subset hx
  have hx₁ := hx'.2.trans hp₁
  have hsin : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 (hx₁.trans (by linarith only [Real.pi_pos]))
  have hcos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (show -(Real.pi/2) ≤ x by linarith only [Real.pi_pos,hx'.1]) hx₁
  have hS := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ x by linarith only [Real.pi_pos,hx'.1]) hp₁ hx'.2
  rw [hpS] at hS
  have hsq := pow_le_pow_left₀ hsin hS 2
  rw [(angular_third 6 (by decide) x).deriv]
  norm_num
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hcos 3)) hsin)
    (by linarith only [hsq])

private theorem six_curvature_dec : AntitoneOn (angularCurvature 6) (Icc peak (Real.pi/2)) := by
  obtain ⟨hp₀,hp₁,hpS⟩ := peak_data
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x _ => (angular_third 6 (by decide) x).continuousAt.continuousWithinAt)
    (fun x _ => (angular_third 6 (by decide) x).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx' : x ∈ Icc peak (Real.pi/2) := interior_subset hx
  have hx₀ := hp₀.trans hx'.1
  have hsin : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx₀ (hx'.2.trans (by linarith only [Real.pi_pos]))
  have hcos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (show -(Real.pi/2) ≤ x by linarith only [Real.pi_pos,hx₀]) hx'.2
  have hS := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ peak by linarith only [Real.pi_pos,hp₀]) hx'.2 hx'.1
  rw [hpS] at hS
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2/3) hS 2
  rw [(angular_third 6 (by decide) x).deriv]
  norm_num
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hcos 3)) hsin) (by linarith only [hsq])

private theorem six_curvature_tail (x : ℝ) (hx : x ∈ Icc (Real.pi/2) sixHigh) :
    angularCurvature 6 x ≤ 9/5 := by
  have ht : |x-Real.pi/2| ≤ (1:ℝ)/80 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    unfold sixHigh at hx
    linarith only [hx.2, Real.pi_lt_d20]
  have hc := (Real.abs_cos_sub_cos_le x (Real.pi/2)).trans ht
  rw [Real.cos_pi_div_two,sub_zero] at hc
  have hpow := pow_le_pow_left₀ (abs_nonneg (Real.cos x)) hc 4
  rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ Real.cos x^4)] at hpow
  have hsin : Real.sin x^2 ≤ 1 := by nlinarith only [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
  unfold angularCurvature
  norm_num
  -- The upper comparison is valid even if the original curvature factor is negative.
  by_cases hh : 0 ≤ 6*Real.sin x^2-1
  · have h' := mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ)≤6))
      (show 6*Real.sin x^2-1 ≤ 5 by linarith only [hsin]) hh (by positivity)
    exact h'.trans (by norm_num)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hh)).trans (by norm_num)

private theorem six_curvature_center : 9/5 ≤ angularCurvature 6 sixMean := by
  obtain ⟨hl,hu,_,_⟩ := sixCosBounds
  have hp : 0 ≤ pentagonCos := by linarith only [hl]
  have h₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 80901/100000) hl 4
  have h₂ := pow_le_pow_left₀ hp hu 2
  have hsin : Real.sin sixMean^2 = 1-pentagonCos^2 := by
    change Real.sin sixMean^2 = 1-Real.cos sixMean^2
    linarith only [Real.sin_sq_add_cos_sq sixMean]
  have hf : 5-6*((80902:ℝ)/100000)^2 ≤ 6*Real.sin sixMean^2-1 := by
    rw [hsin]
    linarith only [h₂]
  have h := mul_le_mul h₄ hf (by norm_num)
    (pow_nonneg hp 4)
  change 9/5 ≤ 6*pentagonCos^4*(6*Real.sin sixMean^2-1)
  linarith only [h]

private noncomputable def bumpSlope (x : ℝ) : ℝ :=
  angularSlope 6 x - angularSlope 6 sixMean - (9/5)*(x-sixMean)

private theorem bump_der (x : ℝ) : HasDerivAt sixBump (bumpSlope x) x := by
  have h := ((angular_deriv 6 x).sub_const (angularPower 6 sixMean)).sub
    (((hasDerivAt_id x).sub_const sixMean).const_mul (angularSlope 6 sixMean))
  convert h.sub (((hasDerivAt_id x).sub_const sixMean).pow 2 |>.const_mul (9/10)) using 1
  · rfl
  · norm_num [bumpSlope]; ring

private theorem bump_der₂ (x : ℝ) : HasDerivAt bumpSlope (angularCurvature 6 x-9/5) x := by
  convert ((angular_second 6 (by decide) x).sub_const (angularSlope 6 sixMean)).sub
    (((hasDerivAt_id x).sub_const sixMean).const_mul (9/5)) using 1
  · rfl
  · ring

private theorem bump_on_convex (a b : ℝ)
    (h : ∀ x ∈ Icc a b, 9/5 ≤ angularCurvature 6 x) : ConvexOn ℝ (Icc a b) sixBump := by
  apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
    (fun x _ => (bump_der x).differentiableAt.differentiableWithinAt)
  · rw [show deriv sixBump = bumpSlope from funext fun x => (bump_der x).deriv]
    exact fun x _ => (bump_der₂ x).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv sixBump) x
    rw [show deriv sixBump = bumpSlope from funext fun x => (bump_der x).deriv,
      (bump_der₂ x).deriv]
    exact sub_nonneg.mpr (h x hx)

private theorem bump_on_concave (a b : ℝ)
    (h : ∀ x ∈ Ioo a b, angularCurvature 6 x ≤ 9/5) : ConcaveOn ℝ (Icc a b) sixBump := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
    (fun x _ => (bump_der x).continuousAt.continuousWithinAt)
    (fun x _ => (bump_der x).differentiableAt.differentiableWithinAt)
  · rw [show deriv sixBump = bumpSlope from funext fun x => (bump_der x).deriv]
    exact fun x _ => (bump_der₂ x).differentiableAt.differentiableWithinAt
  · intro x hx
    change deriv (deriv sixBump) x ≤ 0
    rw [show deriv sixBump = bumpSlope from funext fun x => (bump_der x).deriv,
      (bump_der₂ x).deriv]
    exact sub_nonpos.mpr (h x (by simpa only [interior_Icc] using hx))

theorem six_single_residual {x : ℝ} (hx : x ∈ Icc (39/100) sixHigh) :
    (9/10)*(x-sixMean)^2 ≤ angularResidual 6 x sixMean := by
  have ham : (0:ℝ) ≤ sixMean := by unfold sixMean; positivity
  have hmd : sixMean ≤ Real.pi/2 := by unfold sixMean; linarith only [Real.pi_pos]
  have hhigh : Real.pi/2 ≤ sixHigh := by unfold sixHigh; linarith only [Real.pi_gt_d20]
  have hlow : (39/100:ℝ) ≤ sixMean := by unfold sixMean; linarith only [Real.pi_gt_d20]
  obtain ⟨L,R,hL₀,hLm,hmR,hR₁,hleft,hmid,hright⟩ := unimodal_threshold
    (f := angularCurvature 6) (continuous_iff_continuousAt.mpr
      (fun z => (angular_third 6 (by decide) z).continuousAt))
    ham hmd six_curvature_inc six_curvature_dec six_curvature_center
  have hxL : max (39/100) L ≤ sixMean := max_le hlow hLm
  have hz : sixBump sixMean = 0 := by simp [sixBump,angularResidual]
  have hm : HasDerivAt sixBump 0 sixMean := by simpa [bumpSlope] using bump_der sixMean
  have hleft' : ConcaveOn ℝ (Icc (39/100) (max (39/100) L)) sixBump := by
    apply bump_on_concave
    intro y hy
    have hyL : y < L := (lt_max_iff.mp hy.2).resolve_left (not_lt_of_gt hy.1)
    exact hleft y ⟨by linarith only [hy.1],hyL⟩
  have hright' : ConcaveOn ℝ (Icc R sixHigh) sixBump := by
    apply bump_on_concave
    intro y hy
    by_cases hh : y < Real.pi/2
    · exact hright y ⟨hy.1,hh⟩
    · exact six_curvature_tail y ⟨le_of_not_gt hh,hy.2.le⟩
  have hmid' : ConvexOn ℝ (Icc (max (39/100) L) R) sixBump := by
    apply bump_on_convex
    exact fun y hy => hmid y ⟨(le_max_right _ _).trans hy.1,hy.2⟩
  have h := residual_nonnegative_of_three_intervals (le_max_left _ _) hxL hmR
    (hR₁.trans hhigh) hleft' hmid' hright' six_low_endpoint six_high_endpoint hz hm x hx
  exact sub_nonneg.mp (show 0 ≤ angularResidual 6 x sixMean - (9/10)*(x-sixMean)^2 from h)

end EB93
