import SevenAngular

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

private noncomputable def peak : ℝ := Real.arcsin (Real.sqrt 19/7)

private theorem peak_data : 0 ≤ peak ∧ peak ≤ Real.pi/2 ∧ Real.sin peak = Real.sqrt 19/7 := by
  unfold peak
  exact ⟨Real.arcsin_nonneg.mpr (by positivity), Real.arcsin_le_pi_div_two _,
    Real.sin_arcsin (by have h : 0 ≤ Real.sqrt 19 := Real.sqrt_nonneg _; linarith) (by
      have h : Real.sqrt 19 ≤ 7 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      linarith only [h])⟩

private theorem seven_curvature_inc : MonotoneOn (angularCurvature 7) (Icc 0 peak) := by
  obtain ⟨hp₀,hp₁,hpS⟩ := peak_data
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ => (angular_third 7 (by decide) x).continuousAt.continuousWithinAt)
    (fun x _ => (angular_third 7 (by decide) x).differentiableAt.differentiableWithinAt)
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
  have hcrit : (Real.sqrt 19/7)^2 = (19:ℝ)/49 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤19)]; norm_num
  have hsq := pow_le_pow_left₀ hsin hS 2
  rw [hcrit] at hsq
  rw [(angular_third 7 (by decide) x).deriv]
  norm_num
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hcos 4)) hsin)
    (by linarith only [hsq])

private theorem seven_curvature_dec : AntitoneOn (angularCurvature 7) (Icc peak (Real.pi/2)) := by
  obtain ⟨hp₀,hp₁,hpS⟩ := peak_data
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x _ => (angular_third 7 (by decide) x).continuousAt.continuousWithinAt)
    (fun x _ => (angular_third 7 (by decide) x).differentiableAt.differentiableWithinAt)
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
  have hcrit : (Real.sqrt 19/7)^2 = (19:ℝ)/49 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤19)]; norm_num
  have hsq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤Real.sqrt 19/7) hS 2
  rw [hcrit] at hsq
  rw [(angular_third 7 (by decide) x).deriv]
  norm_num
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hcos 4)) hsin) (by linarith only [hsq])

private noncomputable def bumpSlope (x : ℝ) : ℝ :=
  angularSlope 7 x - angularSlope 7 sixMean - (9/5)*(x-sixMean)

private theorem bump_der (x : ℝ) : HasDerivAt sevenBump (bumpSlope x) x := by
  have h := ((angular_deriv 7 x).sub_const (angularPower 7 sixMean)).sub
    (((hasDerivAt_id x).sub_const sixMean).const_mul (angularSlope 7 sixMean))
  convert h.sub (((hasDerivAt_id x).sub_const sixMean).pow 2 |>.const_mul (9/10)) using 1
  · rfl
  · norm_num [bumpSlope]; ring

private theorem bump_der₂ (x : ℝ) : HasDerivAt bumpSlope (angularCurvature 7 x-9/5) x := by
  convert ((angular_second 7 (by decide) x).sub_const (angularSlope 7 sixMean)).sub
    (((hasDerivAt_id x).sub_const sixMean).const_mul (9/5)) using 1
  · rfl
  · ring

private theorem bump_on_convex (a b : ℝ)
    (h : ∀ x ∈ Icc a b, 9/5 ≤ angularCurvature 7 x) : ConvexOn ℝ (Icc a b) sevenBump := by
  apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
    (fun x _ => (bump_der x).differentiableAt.differentiableWithinAt)
  · rw [show deriv sevenBump = bumpSlope from funext fun x => (bump_der x).deriv]
    exact fun x _ => (bump_der₂ x).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv sevenBump) x
    rw [show deriv sevenBump = bumpSlope from funext fun x => (bump_der x).deriv,
      (bump_der₂ x).deriv]
    exact sub_nonneg.mpr (h x hx)

private theorem bump_on_concave (a b : ℝ)
    (h : ∀ x ∈ Ioo a b, angularCurvature 7 x ≤ 9/5) : ConcaveOn ℝ (Icc a b) sevenBump := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
    (fun x _ => (bump_der x).continuousAt.continuousWithinAt)
    (fun x _ => (bump_der x).differentiableAt.differentiableWithinAt)
  · rw [show deriv sevenBump = bumpSlope from funext fun x => (bump_der x).deriv]
    exact fun x _ => (bump_der₂ x).differentiableAt.differentiableWithinAt
  · intro x hx
    change deriv (deriv sevenBump) x ≤ 0
    rw [show deriv sevenBump = bumpSlope from funext fun x => (bump_der x).deriv,
      (bump_der₂ x).deriv]
    exact sub_nonpos.mpr (h x (by simpa only [interior_Icc] using hx))

theorem seven_single_residual {x : ℝ} (hx : x ∈ Icc (2/5) sevenHigh) :
    (9/10)*(x-sixMean)^2 ≤ angularResidual 7 x sixMean := by
  have ham : (0:ℝ) ≤ sixMean := by unfold sixMean; positivity
  have hmd : sixMean ≤ Real.pi/2 := by unfold sixMean; linarith only [Real.pi_pos]
  have hlow : (2/5:ℝ) ≤ sixMean := by unfold sixMean; linarith only [Real.pi_gt_d20]
  have hhigh : sixMean ≤ sevenHigh := by unfold sixMean sevenHigh; linarith only [Real.pi_gt_d20]
  obtain ⟨L,R,hL₀,hLm,hmR,hR₁,hleft,hmid,hright⟩ := unimodal_threshold
    (f := angularCurvature 7) (continuous_iff_continuousAt.mpr
      (fun z => (angular_third 7 (by decide) z).continuousAt))
    ham hmd seven_curvature_inc seven_curvature_dec seven_curvature_center
  have hxL : max (2/5) L ≤ sixMean := max_le hlow hLm
  have hxR : sixMean ≤ min R sevenHigh := le_min hmR hhigh
  have hz : sevenBump sixMean = 0 := by simp [sevenBump,angularResidual]
  have hm : HasDerivAt sevenBump 0 sixMean := by simpa [bumpSlope] using bump_der sixMean
  have hleft' : ConcaveOn ℝ (Icc (2/5) (max (2/5) L)) sevenBump := by
    apply bump_on_concave
    intro y hy
    have hyL : y < L := (lt_max_iff.mp hy.2).resolve_left (not_lt_of_gt hy.1)
    exact hleft y ⟨by linarith only [hy.1],hyL⟩
  have hright' : ConcaveOn ℝ (Icc (min R sevenHigh) sevenHigh) sevenBump := by
    apply bump_on_concave
    intro y hy
    have hyR : R < y := (min_lt_iff.mp hy.1).resolve_right (not_lt_of_gt hy.2)
    exact hright y ⟨hyR,hy.2.trans_le seven_high_lt_half⟩
  have hmid' : ConvexOn ℝ (Icc (max (2/5) L) (min R sevenHigh)) sevenBump := by
    apply bump_on_convex
    exact fun y hy => hmid y ⟨(le_max_right _ _).trans hy.1,hy.2.trans (min_le_left _ _)⟩
  have h := residual_nonnegative_of_three_intervals (le_max_left _ _) hxL hxR
    (min_le_right _ _) hleft' hmid' hright' seven_low_endpoint seven_high_endpoint hz hm x hx
  exact sub_nonneg.mp (show 0 ≤ angularResidual 7 x sixMean - (9/10)*(x-sixMean)^2 from h)

noncomputable def sevenPairHigh : ℝ := Real.pi-3*(2/5)

private theorem cos_upper_taylor {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1-x^2/2+x^4/24 := by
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
  have h := hg' (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
    (show x ∈ Ici 0 from mem_Ici.mpr hx) hx
  simpa [sub_nonneg] using h

private theorem seven_pair_left_curvature : angularCurvature 7 (4/5) ≤ 31/10 := by
  have hl : (696:ℝ)/1000 ≤ Real.cos (4/5) :=
    (by norm_num : (696:ℝ)/1000 ≤ 1-(4/5)^2/2+(4/5)^4/24-(4/5)^6/720).trans
      (cosine_taylor_lower (by norm_num))
  have hu : Real.cos (4/5) ≤ (698:ℝ)/1000 :=
    (cos_upper_taylor (by norm_num)).trans (by norm_num)
  have hp : 0 ≤ Real.cos (4/5) := by linarith only [hl]
  have hu₅ := pow_le_pow_left₀ hp hu 5
  have hl₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 696/1000) hl 2
  have hsin : Real.sin (4/5)^2 = 1-Real.cos (4/5)^2 := by
    linarith only [Real.sin_sq_add_cos_sq (4/5)]
  have hf : 6-7*Real.cos (4/5)^2 ≤ 6-7*((696:ℝ)/1000)^2 := by linarith only [hl₂]
  have h := (mul_le_mul_of_nonneg_left hf (pow_nonneg hp 5)).trans
    (mul_le_mul_of_nonneg_right hu₅ (by norm_num : 0 ≤ 6-7*((696:ℝ)/1000)^2))
  unfold angularCurvature
  rw [hsin]
  norm_num
  nlinarith only [h]

private theorem peak_le_pair_left : peak ≤ 4/5 := by
  obtain ⟨hp₀,hp₁,hps⟩ := peak_data
  by_contra! hn
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos] :
    -(Real.pi/2) ≤ (4/5:ℝ)) hp₁ hn.le
  have hu : Real.sqrt 19 ≤ (21:ℝ)/5+1/5 := Real.sqrt_le_iff.2 ⟨by norm_num,by norm_num⟩
  rw [hps] at hs
  linarith only [hu,hs,Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 4/5)]

private theorem seven_pair_tail (x : ℝ) (hx : x ∈ Icc (Real.pi/2) sevenPairHigh) :
    angularCurvature 7 x ≤ 31/10 := by
  have ht : |x-Real.pi/2| ≤ (1:ℝ)/2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    have hh := hx.2
    unfold sevenPairHigh at hh
    linarith only [hh, Real.pi_lt_d20]
  have hc := (Real.abs_cos_sub_cos_le x (Real.pi/2)).trans ht
  rw [Real.cos_pi_div_two,sub_zero] at hc
  have hpow := pow_le_pow_left₀ (abs_nonneg (Real.cos x)) hc 2
  rw [← abs_pow, abs_of_nonneg (sq_nonneg (Real.cos x))] at hpow
  have hcos : Real.cos x ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hx.1
    (by have hh := hx.2; unfold sevenPairHigh at hh; linarith only [hh,Real.pi_pos])
  have hcos5 : Real.cos x ^ 5 ≤ 0 := by
    rw [show (5:ℕ)=4+1 by decide, pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos
  have hsin : 0 ≤ 7*Real.sin x^2-1 := by
    linarith only [hpow,Real.sin_sq_add_cos_sq x]
  unfold angularCurvature
  norm_num
  exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hcos5)
    hsin).trans (by norm_num)

theorem seven_pair_curvature (x : ℝ) (hx : x ∈ Icc (4/5) sevenPairHigh) :
    angularCurvature 7 x ≤ 31/10 := by
  by_cases h : x ≤ Real.pi/2
  · have hL : (4/5:ℝ) ∈ Icc peak (Real.pi/2) :=
      ⟨peak_le_pair_left, by linarith only [Real.pi_gt_d20]⟩
    have hR : x ∈ Icc peak (Real.pi/2) := ⟨peak_le_pair_left.trans hx.1,h⟩
    exact (seven_curvature_dec hL hR hx.1).trans seven_pair_left_curvature
  · exact seven_pair_tail x ⟨le_of_not_ge h,hx.2⟩

theorem seven_pair_residual {x : ℝ} (hx : x ∈ Icc (4/5) sevenPairHigh) :
    angularResidual 7 x (2*sixMean) ≤ (31/20)*(x-2*sixMean)^2 := by
  have hm : 2*sixMean ∈ Icc (4/5) sevenPairHigh := by
    unfold sixMean sevenPairHigh
    exact ⟨by linarith only [Real.pi_gt_d20],by linarith only [Real.pi_gt_d20]⟩
  apply angular_quadratic_upper_of_curvature 7 (by decide) hm _ x hx
  intro z hz
  linarith only [seven_pair_curvature z hz]

end EB93
