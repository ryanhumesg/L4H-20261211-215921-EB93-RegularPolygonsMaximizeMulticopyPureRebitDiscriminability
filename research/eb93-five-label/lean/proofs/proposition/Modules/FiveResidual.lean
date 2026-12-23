import FiveResidualEndpoints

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

private noncomputable def peak : ℝ := Real.arcsin (Real.sqrt 13/5)

private theorem peak_data : 0 ≤ peak ∧ peak ≤ Real.pi/2 ∧ Real.sin peak = Real.sqrt 13/5 := by
  unfold peak
  exact ⟨Real.arcsin_nonneg.mpr (by positivity), Real.arcsin_le_pi_div_two _,
    Real.sin_arcsin (by have h : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg _; linarith) (by
      have h : Real.sqrt 13 ≤ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      linarith only [h])⟩

private theorem five_curvature_inc : MonotoneOn (angularCurvature 5) (Icc 0 peak) := by
  obtain ⟨hp₀,hp₁,hpS⟩ := peak_data
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ => (angular_third 5 (by decide) x).continuousAt.continuousWithinAt)
    (fun x _ => (angular_third 5 (by decide) x).differentiableAt.differentiableWithinAt)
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
  have hcrit : (Real.sqrt 13/5)^2 = (13:ℝ)/25 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤13)]; norm_num
  have hsq := pow_le_pow_left₀ hsin hS 2
  rw [hcrit] at hsq
  rw [(angular_third 5 (by decide) x).deriv]
  norm_num
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hcos 2)) hsin)
    (by linarith only [hsq])

private theorem five_curvature_dec : AntitoneOn (angularCurvature 5) (Icc peak (Real.pi/2)) := by
  obtain ⟨hp₀,hp₁,hpS⟩ := peak_data
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x _ => (angular_third 5 (by decide) x).continuousAt.continuousWithinAt)
    (fun x _ => (angular_third 5 (by decide) x).differentiableAt.differentiableWithinAt)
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
  have hcrit : (Real.sqrt 13/5)^2 = (13:ℝ)/25 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤13)]; norm_num
  have hsq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤Real.sqrt 13/5) hS 2
  rw [hcrit] at hsq
  rw [(angular_third 5 (by decide) x).deriv]
  norm_num
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hcos 2)) hsin) (by linarith only [hsq])

private noncomputable def bump (y A x : ℝ) : ℝ :=
  angularResidual 5 x y-A*(x-y)^2

private noncomputable def bumpSlope (y A x : ℝ) : ℝ :=
  angularSlope 5 x-angularSlope 5 y-2*A*(x-y)

private theorem bump_der (y A x : ℝ) : HasDerivAt (bump y A) (bumpSlope y A x) x := by
  have h := ((angular_deriv 5 x).sub_const (angularPower 5 y)).sub
    (((hasDerivAt_id x).sub_const y).const_mul (angularSlope 5 y))
  convert h.sub (((hasDerivAt_id x).sub_const y).pow 2 |>.const_mul A) using 1
  · rfl
  · norm_num [bumpSlope]; ring

private theorem bump_der₂ (y A x : ℝ) :
    HasDerivAt (bumpSlope y A) (angularCurvature 5 x-2*A) x := by
  convert ((angular_second 5 (by decide) x).sub_const (angularSlope 5 y)).sub
    (((hasDerivAt_id x).sub_const y).const_mul (2*A)) using 1
  · rfl
  · ring

private theorem bump_convex (y A a b : ℝ)
    (h : ∀ x ∈ Ioo a b, 2*A ≤ angularCurvature 5 x) : ConvexOn ℝ (Icc a b) (bump y A) := by
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    (fun x _ => (bump_der y A x).continuousAt.continuousWithinAt)
    (fun x _ => (bump_der y A x).differentiableAt.differentiableWithinAt)
  · rw [show deriv (bump y A) = bumpSlope y A from funext fun x => (bump_der y A x).deriv]
    exact fun x _ => (bump_der₂ y A x).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv (bump y A)) x
    rw [show deriv (bump y A) = bumpSlope y A from funext fun x => (bump_der y A x).deriv,
      (bump_der₂ y A x).deriv]
    exact sub_nonneg.mpr (h x (by simpa only [interior_Icc] using hx))

private theorem bump_concave (y A a b : ℝ)
    (h : ∀ x ∈ Ioo a b, angularCurvature 5 x ≤ 2*A) : ConcaveOn ℝ (Icc a b) (bump y A) := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
    (fun x _ => (bump_der y A x).continuousAt.continuousWithinAt)
    (fun x _ => (bump_der y A x).differentiableAt.differentiableWithinAt)
  · rw [show deriv (bump y A) = bumpSlope y A from funext fun x => (bump_der y A x).deriv]
    exact fun x _ => (bump_der₂ y A x).differentiableAt.differentiableWithinAt
  · intro x hx
    change deriv (deriv (bump y A)) x ≤ 0
    rw [show deriv (bump y A) = bumpSlope y A from funext fun x => (bump_der y A x).deriv,
      (bump_der₂ y A x).deriv]
    exact sub_nonpos.mpr (h x (by simpa only [interior_Icc] using hx))

private theorem bump_zero (y A : ℝ) : bump y A y = 0 := by simp [bump,angularResidual]
private theorem bump_tangent (y A : ℝ) : HasDerivAt (bump y A) 0 y := by
  simpa [bumpSlope] using bump_der y A y

private theorem five_curvature_tail (x : ℝ) (hx : x ∈ Icc (Real.pi/2) fivePairHigh) :
    angularCurvature 5 x ≤ 0 := by
  have hlo : 1 ≤ Real.pi-x := by unfold fivePairHigh at hx; linarith only [hx.2]
  have hhi : Real.pi-x ≤ Real.pi/2 := by linarith only [hx.1]
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ (1:ℝ) by linarith only [Real.pi_pos]) hhi hlo
  rw [Real.sin_pi_sub] at hs
  have hs0 : (5:ℝ)/6 ≤ Real.sin x := by
    linarith only [hs,Real.sin_ge_sub_cube (by norm_num : (0:ℝ)≤1)]
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5/6) hs0 2
  have hcos : Real.cos x ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hx.1
    (by unfold fivePairHigh at hx; linarith only [hx.2,Real.pi_pos])
  have hp : Real.cos x^3 ≤ 0 := by
    rw [show (3:ℕ)=2+1 by decide,pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hcos
  unfold angularCurvature
  norm_num
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hp) (by linarith only [hsq])

private theorem curvature_at_two_thirds : 39/25 ≤ angularCurvature 5 (2/3) := by
  have hcL : (78:ℝ)/100 ≤ Real.cos (2/3) :=
    (by norm_num : (78:ℝ)/100 ≤ 1-(2/3)^2/2+(2/3)^4/24-(2/3)^6/720).trans
      (cosine_taylor_lower (by norm_num))
  have hcU : Real.cos (2/3) ≤ (8:ℝ)/10 :=
    (seven_cos_upper_taylor (by norm_num)).trans (by norm_num)
  have hp₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤78/100) hcL 3
  have hp₂ := pow_le_pow_left₀ (by linarith only [hcL] : 0 ≤ Real.cos (2/3)) hcU 2
  have hs := Real.sin_sq_add_cos_sq (2/3)
  have hp := mul_le_mul hp₃ (show (4:ℝ)/5 ≤ 5*Real.sin (2/3)^2-1 by linarith only [hp₂,hs])
    (by norm_num) (by positivity)
  unfold angularCurvature
  norm_num
  linarith only [hp]

private theorem five_threshold {m y : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m ≤ Real.pi/2)
    (hy : y ≤ angularCurvature 5 m) :
    ∃ L R, 0 ≤ L ∧ L ≤ m ∧ m ≤ R ∧ R ≤ Real.pi/2 ∧
      (∀ x ∈ Ioo 0 L, angularCurvature 5 x ≤ y) ∧
      (∀ x ∈ Icc L R, y ≤ angularCurvature 5 x) ∧
      (∀ x ∈ Ioo R (Real.pi/2), angularCurvature 5 x ≤ y) :=
  unimodal_threshold (f := angularCurvature 5)
    (continuous_iff_continuousAt.mpr fun x => (angular_third 5 (by decide) x).continuousAt)
    hm₀ hm₁ five_curvature_inc five_curvature_dec hy

theorem five_single_left {x : ℝ} (hx : x ∈ Icc (1/3) sixMean) :
    (2/5)*(x-sixMean)^2 ≤ angularResidual 5 x sixMean := by
  have h0 : 0 ≤ sixMean := by unfold sixMean; positivity
  have h1 : sixMean ≤ Real.pi/2 := by unfold sixMean; linarith only [Real.pi_pos]
  have h2 : (1:ℝ)/3 ≤ sixMean := by unfold sixMean; linarith only [Real.pi_gt_d20]
  obtain ⟨L,R,_,hLm,hmR,_,hleft,hmid,_⟩ := five_threshold h0 h1
    (show 2*(2/5) ≤ angularCurvature 5 sixMean by linarith only [five_center_curvature.1])
  have hh : 0 ≤ bump sixMean (2/5) x := by
    apply residual_nonnegative_of_three_intervals (f := bump sixMean (2/5)) (L := max (1/3) L) (R := sixMean)
      (le_max_left _ _) (max_le h2 hLm) le_rfl le_rfl
      _ _ _ (sub_nonneg.mpr five_single_lower_endpoint) _
      (bump_zero _ _) (bump_tangent _ _) x hx
    · apply bump_concave
      intro z hz
      have hzL : z < L := (lt_max_iff.mp hz.2).resolve_left (not_lt_of_gt hz.1)
      exact hleft z ⟨by linarith only [hz.1],hzL⟩
    · apply bump_convex
      exact fun z hz => hmid z ⟨(le_max_right _ _).trans hz.1.le,hz.2.le.trans hmR⟩
    · exact bump_concave _ _ _ _ fun _ hz => (lt_irrefl _ (hz.1.trans hz.2)).elim
    · rw [bump_zero]
  exact sub_nonneg.mp hh

theorem five_single_right {x : ℝ} (hx : x ∈ Icc sixMean fiveSingleHigh) :
    (4/5)*(x-sixMean)^2 ≤ angularResidual 5 x sixMean := by
  have h0 : 0 ≤ sixMean := by unfold sixMean; positivity
  have h1 : sixMean ≤ Real.pi/2 := by unfold sixMean; linarith only [Real.pi_pos]
  have hb : Real.pi/2 ≤ fiveSingleHigh := by unfold fiveSingleHigh; linarith only [Real.pi_gt_d20]
  obtain ⟨L,R,_,hLm,hmR,hRb,_,hmid,hright⟩ := five_threshold h0 h1
    (show 2*(4/5) ≤ angularCurvature 5 sixMean by linarith only [five_center_curvature.1])
  have hh : 0 ≤ bump sixMean (4/5) x := by
    apply residual_nonnegative_of_three_intervals (f := bump sixMean (4/5)) (L := sixMean) (R := R)
      le_rfl le_rfl hmR (hRb.trans hb) _ _ _ _
      (sub_nonneg.mpr five_single_upper_endpoint) (bump_zero _ _) (bump_tangent _ _) x hx
    · exact bump_concave _ _ _ _ fun _ hz => (lt_irrefl _ (hz.1.trans hz.2)).elim
    · apply bump_convex
      exact fun z hz => hmid z ⟨hLm.trans hz.1.le,hz.2.le⟩
    · apply bump_concave
      intro z hz
      by_cases hz' : z < Real.pi/2
      · exact hright z ⟨hz.1,hz'⟩
      · have hlimit : z ≤ fivePairHigh := by
          have h := hz.2
          unfold fiveSingleHigh fivePairHigh at *
          linarith only [h]
        exact (five_curvature_tail z ⟨le_of_not_gt hz',hlimit⟩).trans (by norm_num)
    · rw [bump_zero]
  exact sub_nonneg.mp hh

theorem five_pair_left {x : ℝ} (hx : x ∈ Icc (2/3) (2*sixMean)) :
    angularResidual 5 x (2*sixMean) ≤ (39/50)*(x-2*sixMean)^2 := by
  obtain ⟨L,R,_,hL,hmR,_,_,hmid,hright⟩ := five_threshold
    (show (0:ℝ) ≤ 2/3 by norm_num)
    (show (2:ℝ)/3 ≤ Real.pi/2 by linarith only [Real.pi_gt_d20])
    (show 2*(39/50) ≤ angularCurvature 5 (2/3) by linarith only [curvature_at_two_thirds])
  have hm : (2:ℝ)/3 ≤ 2*sixMean := by unfold sixMean; linarith only [Real.pi_gt_d20]
  have hm' : 2*sixMean ≤ Real.pi/2 := by unfold sixMean; linarith only [Real.pi_pos]
  have hR : R ≤ 2*sixMean := by
    by_contra! hn
    have h := hmid (2*sixMean) ⟨hL.trans hm,hn.le⟩
    linarith only [h,five_center_curvature.2]
  have hz : (-bump (2*sixMean) (39/50)) (2*sixMean) = 0 := by simp [Pi.neg_apply,bump_zero]
  have ht : HasDerivAt (-bump (2*sixMean) (39/50)) 0 (2*sixMean) := by
    simpa only [neg_zero] using (bump_tangent (2*sixMean) (39/50)).neg
  have hh : 0 ≤ (-bump (2*sixMean) (39/50)) x := by
    apply residual_nonnegative_of_three_intervals (L := R) (R := 2*sixMean)
      hmR hR le_rfl le_rfl _ _ _ _ (by rw [hz]) hz ht x hx
    · apply ConvexOn.neg
      apply bump_convex
      exact fun z hz => hmid z ⟨hL.trans hz.1.le,hz.2.le⟩
    · apply ConcaveOn.neg
      apply bump_concave
      exact fun z hz => hright z ⟨hz.1,hz.2.trans_le hm'⟩
    · exact (bump_convex _ _ _ _ fun _ hz' => (lt_irrefl _ (hz'.1.trans hz'.2)).elim).neg
    · exact neg_nonneg.mpr (sub_nonpos.mpr five_pair_lower_endpoint)
  exact sub_nonpos.mp (neg_nonneg.mp hh)

theorem five_pair_right {x : ℝ} (hx : x ∈ Icc (2*sixMean) fivePairHigh) :
    angularResidual 5 x (2*sixMean) ≤ (13/50)*(x-2*sixMean)^2 := by
  have hm : 2*sixMean ≤ Real.pi/2 := by unfold sixMean; linarith only [Real.pi_pos]
  have hPeak : peak ≤ 2*sixMean := by
    obtain ⟨_,hp₁,hpS⟩ := peak_data
    by_contra! hn
    have h0 : 0 ≤ 2*sixMean := by unfold sixMean; positivity
    have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ 2*sixMean by linarith only [Real.pi_pos,h0]) hp₁ hn.le
    rw [hpS] at hs
    have hsq := pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi h0
      (hm.trans (by linarith only [Real.pi_pos]))) hs 2
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤13)] at hsq
    have hcos := pow_le_pow_left₀
      (show 0 ≤ pentagonCosTwo by linarith only [sixCosBounds.2.2.1]) sixCosBounds.2.2.2 2
    change Real.cos (2*sixMean)^2 ≤ _ at hcos
    linarith only [hsq,hcos,Real.sin_sq_add_cos_sq (2*sixMean)]
  apply angular_quadratic_upper_of_curvature 5 (by decide)
    (show 2*sixMean ∈ Icc (2*sixMean) fivePairHigh from
      ⟨le_rfl,by unfold sixMean fivePairHigh; linarith only [Real.pi_gt_d20]⟩) _ x hx
  intro z hz
  by_cases hz' : z ≤ Real.pi/2
  · have h := five_curvature_dec ⟨hPeak,hm⟩ ⟨hPeak.trans hz.1,hz'⟩ hz.1
    linarith only [h,five_center_curvature.2]
  · exact (five_curvature_tail z ⟨le_of_not_ge hz',hz.2⟩).trans (by norm_num)

end EB93
