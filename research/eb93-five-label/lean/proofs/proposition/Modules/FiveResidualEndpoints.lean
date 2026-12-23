import SevenCosBound

open Set

namespace EB93

noncomputable def fiveSingleHigh : ℝ := Real.pi-4/3
noncomputable def fivePairHigh : ℝ := Real.pi-1

private theorem five_center_bounds :
    (62831:ℝ)/100000 ≤ sixMean ∧ sixMean ≤ 62832/100000 ∧
    (125663:ℝ)/100000 ≤ 2*sixMean ∧ 2*sixMean ≤ 125664/100000 := by
  unfold sixMean
  exact ⟨by linarith only [Real.pi_gt_d20], by linarith only [Real.pi_lt_d20],
    by linarith only [Real.pi_gt_d20], by linarith only [Real.pi_lt_d20]⟩

private theorem center_cos_tight :
    (8090169:ℝ)/10000000 ≤ pentagonCos ∧ pentagonCos ≤ 8090170/10000000 ∧
    (3090169:ℝ)/10000000 ≤ pentagonCosTwo ∧ pentagonCosTwo ≤ 3090170/10000000 := by
  have hl : (22360676:ℝ)/10000000 ≤ Real.sqrt 5 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hu : Real.sqrt 5 ≤ (2236068:ℝ)/1000000 := Real.sqrt_le_iff.2 ⟨by norm_num,by norm_num⟩
  rw [pentagonCos_eq,pentagonCosTwo_eq]
  exact ⟨by linarith only [hl],by linarith only [hu],by linarith only [hl],by linarith only [hu]⟩

private theorem center_sin_tight :
    (587785:ℝ)/1000000 ≤ Real.sin sixMean ∧ Real.sin sixMean ≤ 587786/1000000 ∧
    (951056:ℝ)/1000000 ≤ Real.sin (2*sixMean) ∧ Real.sin (2*sixMean) ≤ 951057/1000000 := by
  obtain ⟨h1,h2,h3,h4⟩ := center_cos_tight
  have h (x cL cU sL sU : ℝ) (hx : 0 ≤ Real.sin x)
      (hl : cL ≤ Real.cos x) (hu : Real.cos x ≤ cU) (hcL : 0 ≤ cL)
      (hsL : 0 ≤ sL) (hsU : 0 ≤ sU) (hl' : sL^2+cU^2 ≤ 1) (hu' : 1 ≤ sU^2+cL^2) :
      sL ≤ Real.sin x ∧ Real.sin x ≤ sU := by
    have hp := hcL.trans hl
    have hc₂ := pow_le_pow_left₀ hp hu 2
    have hc₁ := pow_le_pow_left₀ hcL hl 2
    have he := Real.sin_sq_add_cos_sq x
    have hL := Real.sqrt_le_sqrt (show sL^2 ≤ Real.sin x^2 by linarith only [hl',hc₂,he])
    have hU := Real.sqrt_le_sqrt (show Real.sin x^2 ≤ sU^2 by linarith only [hu',hc₁,he])
    exact ⟨by simpa only [Real.sqrt_sq hsL,Real.sqrt_sq hx] using hL,
      by simpa only [Real.sqrt_sq hsU,Real.sqrt_sq hx] using hU⟩
  have hn (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ Real.pi) : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx hy
  have hs :=
    (h sixMean _ _ (587785/1000000) (587786/1000000) (hn _ (by unfold sixMean; positivity)
      (by unfold sixMean; linarith only [Real.pi_pos])) h1 h2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have ht :=
    (h (2*sixMean) _ _ (951056/1000000) (951057/1000000) (hn _ (by unfold sixMean; positivity)
      (by unfold sixMean; linarith only [Real.pi_pos])) h3 h4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

  exact ⟨hs.1,hs.2,ht.1,ht.2⟩
private theorem slopes :
    (125897:ℝ)/100000 ≤ -angularSlope 5 sixMean ∧ -angularSlope 5 sixMean ≤ 125899/100000 ∧
    (43361:ℝ)/1000000 ≤ -angularSlope 5 (2*sixMean) ∧
    -angularSlope 5 (2*sixMean) ≤ 43363/1000000 := by
  obtain ⟨cL,cU,dL,dU⟩ := center_cos_tight
  obtain ⟨sL,sU,tL,tU⟩ := center_sin_tight
  have c0 : 0 ≤ pentagonCos := by linarith only [cL]
  have d0 : 0 ≤ pentagonCosTwo := by linarith only [dL]
  have L₁ := mul_le_mul (pow_le_pow_left₀ (by norm_num) cL 4) sL
    (by norm_num) (pow_nonneg c0 4)
  have U₁ := mul_le_mul (pow_le_pow_left₀ c0 cU 4) sU
    (by linarith only [sL]) (by norm_num)
  have L₂ := mul_le_mul (pow_le_pow_left₀ (by norm_num) dL 4) tL
    (by norm_num) (pow_nonneg d0 4)
  have U₂ := mul_le_mul (pow_le_pow_left₀ d0 dU 4) tU
    (by linarith only [tL]) (by norm_num)
  change (125897:ℝ)/100000 ≤ -(-5*pentagonCos^4*Real.sin sixMean) ∧
    -(-5*pentagonCos^4*Real.sin sixMean) ≤ 125899/100000 ∧
    (43361:ℝ)/1000000 ≤ -(-5*pentagonCosTwo^4*Real.sin (2*sixMean)) ∧
    -(-5*pentagonCosTwo^4*Real.sin (2*sixMean)) ≤ 43363/1000000
  exact ⟨by linarith only [L₁],by linarith only [U₁],by linarith only [L₂],by linarith only [U₂]⟩

private theorem center_powers :
    angularPower 5 sixMean ≤ (346569:ℝ)/1000000 ∧
      (2817:ℝ)/1000000 ≤ angularPower 5 (2*sixMean) := by
  obtain ⟨cL,cU,dL,dU⟩ := center_cos_tight
  exact ⟨(pow_le_pow_left₀ (by linarith only [cL] : 0 ≤ pentagonCos) cU 5).trans (by norm_num),
    (by norm_num : (2817:ℝ)/1000000 ≤ (3090169/10000000)^5).trans
      (pow_le_pow_left₀ (by norm_num) dL 5)⟩

theorem five_single_lower_endpoint :
    (2/5)*(1/3-sixMean)^2 ≤ angularResidual 5 (1/3) sixMean := by
  obtain ⟨hmL,hmU,_,_⟩ := five_center_bounds
  have hd : sixMean-1/3 ≤ (294987:ℝ)/1000000 := by linarith only [hmU]
  have hd₀ : 0 ≤ sixMean-1/3 := by linarith only [hmL]
  have hdp := pow_le_pow_left₀ hd₀ hd 2
  have hc : (94495:ℝ)/100000 ≤ Real.cos (1/3) :=
    (by norm_num : (94495:ℝ)/100000 ≤ 1-(1/3)^2/2+(1/3)^4/24-(1/3)^6/720).trans
      (cosine_taylor_lower (by norm_num))
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤94495/100000) hc 5
  have hm := mul_le_mul slopes.2.1 hd hd₀ (by norm_num : (0:ℝ)≤125899/100000)
  unfold angularResidual
  change _ ≤ Real.cos (1/3)^5 - angularPower 5 sixMean -
    angularSlope 5 sixMean*(1/3-sixMean)
  nlinarith only [hp,hm,hdp,center_powers.1]

theorem five_single_upper_endpoint :
    (4/5)*(fiveSingleHigh-sixMean)^2 ≤ angularResidual 5 fiveSingleHigh sixMean := by
  have hP := Real.pi_gt_d20
  have hQ := Real.pi_lt_d20
  obtain ⟨hmL,hmU,_,_⟩ := five_center_bounds
  have hd : (11799:ℝ)/10000 ≤ fiveSingleHigh-sixMean := by unfold fiveSingleHigh; linarith only [hP,hmU]
  have hdU : fiveSingleHigh-sixMean ≤ (11801:ℝ)/10000 := by unfold fiveSingleHigh; linarith only [hQ,hmL]
  have hd₀ : 0 ≤ fiveSingleHigh-sixMean := by linarith only [hd]
  have hdp := pow_le_pow_left₀ hd₀ hdU 2
  have ht : |fiveSingleHigh-Real.pi/2| ≤ (24:ℝ)/100 := by
    unfold fiveSingleHigh
    exact abs_le.mpr ⟨by linarith only [hP],by linarith only [hQ]⟩
  have hc := (Real.abs_cos_sub_cos_le fiveSingleHigh (Real.pi/2)).trans ht
  rw [Real.cos_pi_div_two,sub_zero] at hc
  have hp := pow_le_pow_left₀ (abs_nonneg (Real.cos fiveSingleHigh)) hc 5
  rw [← abs_pow] at hp
  have hmul := mul_le_mul slopes.1 hd (by norm_num : (0:ℝ)≤11799/10000)
    (show 0 ≤ -angularSlope 5 sixMean by linarith only [slopes.1])
  unfold angularResidual
  change _ ≤ Real.cos fiveSingleHigh^5 - angularPower 5 sixMean -
    angularSlope 5 sixMean*(fiveSingleHigh-sixMean)
  nlinarith only [(abs_le.mp hp).1,hmul,hdp,center_powers.1]

private theorem cos_two_thirds_upper : Real.cos (2/3) ≤ (78589:ℝ)/100000 := by
  have hsin (x : ℝ) (hx : 0 ≤ x) :
      x-x^3/6+x^5/120-x^7/5040 ≤ Real.sin x := by
    let f := fun y : ℝ => Real.sin y - (y-y^3/6+y^5/120-y^7/5040)
    have hd (z : ℝ) : HasDerivAt f (Real.cos z-(1-z^2/2+z^4/24-z^6/720)) z := by
      have h := (Real.hasDerivAt_sin z).sub
        ((((hasDerivAt_id z).sub (((hasDerivAt_id z).pow 3).div_const 6)).add
          (((hasDerivAt_id z).pow 5).div_const 120)).sub
          (((hasDerivAt_id z).pow 7).div_const 5040))
      convert h using 1
      · rfl
      · norm_num; ring
    have hm : MonotoneOn f (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
      intro z hz
      rw [(hd z).deriv]
      exact sub_nonneg.mpr (cosine_taylor_lower (interior_subset hz))
    have h := hm (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    simpa [f,sub_nonneg] using h
  let f := fun y : ℝ => 1-y^2/2+y^4/24-y^6/720+y^8/40320-Real.cos y
  have hd (z : ℝ) : HasDerivAt f
      (Real.sin z-(z-z^3/6+z^5/120-z^7/5040)) z := by
    have h := ((((((hasDerivAt_id z).pow 2).div_const 2).const_sub 1).add
        (((hasDerivAt_id z).pow 4).div_const 24) |>.sub
        (((hasDerivAt_id z).pow 6).div_const 720)).add
        (((hasDerivAt_id z).pow 8).div_const 40320)).sub (Real.hasDerivAt_cos z)
    convert h using 1
    · rfl
    · norm_num; ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(hd z).deriv]
    exact sub_nonneg.mpr (hsin z (interior_subset hz))
  have h := hm (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
    (show (2/3:ℝ) ∈ Ici 0 from mem_Ici.mpr (by norm_num)) (by norm_num)
  norm_num [f] at h
  linarith only [h]

theorem five_pair_lower_endpoint :
    angularResidual 5 (2/3) (2*sixMean) ≤ (39/50)*(2/3-2*sixMean)^2 := by
  obtain ⟨_,_,hmL,hmU⟩ := five_center_bounds
  have hd : (58996:ℝ)/100000 ≤ 2*sixMean-2/3 := by linarith only [hmL]
  have hdp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤58996/100000) hd 2
  have hc : 0 ≤ Real.cos (2/3) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith only [Real.pi_gt_d20]) (by linarith only [Real.pi_gt_d20])
  have hp := pow_le_pow_left₀ hc cos_two_thirds_upper 5
  have hmul := mul_le_mul slopes.2.2.1 hd (by norm_num : (0:ℝ)≤58996/100000)
    (show 0 ≤ -angularSlope 5 (2*sixMean) by linarith only [slopes.2.2.1])
  unfold angularResidual
  change Real.cos (2/3)^5 - angularPower 5 (2*sixMean) -
    angularSlope 5 (2*sixMean)*(2/3-2*sixMean) ≤ _
  nlinarith only [hp,hmul,hdp,center_powers.2]

theorem five_center_curvature :
    8/5 ≤ angularCurvature 5 sixMean ∧ angularCurvature 5 (2*sixMean) ≤ 13/25 := by
  obtain ⟨cL,cU,dL,dU⟩ := center_cos_tight
  have c0 : 0 ≤ pentagonCos := by linarith only [cL]
  have d0 : 0 ≤ pentagonCosTwo := by linarith only [dL]
  have hE (x : ℝ) : angularCurvature 5 x = 5*Real.cos x^3*(4-5*Real.cos x^2) := by
    unfold angularCurvature
    norm_num
    left
    linarith only [Real.sin_sq_add_cos_sq x]
  rw [hE,hE]
  change 8/5 ≤ 5*pentagonCos^3*(4-5*pentagonCos^2) ∧
    5*pentagonCosTwo^3*(4-5*pentagonCosTwo^2) ≤ 13/25
  have h₂ := pow_le_pow_left₀ c0 cU 2
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8090169/10000000) cL 3
  have h := mul_le_mul h₃ (show 4-5*((8090170:ℝ)/10000000)^2 ≤ 4-5*pentagonCos^2 by linarith only [h₂])
    (by norm_num) (pow_nonneg c0 3)
  have h₂' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3090169/10000000) dL 2
  have h₃' := pow_le_pow_left₀ d0 dU 3
  have h' := (mul_le_mul_of_nonneg_left
    (show 4-5*pentagonCosTwo^2 ≤ 4-5*((3090169:ℝ)/10000000)^2 by linarith only [h₂'])
    (pow_nonneg d0 3)).trans (mul_le_mul_of_nonneg_right h₃' (by norm_num))
  exact ⟨by linarith only [h],by linarith only [h']⟩

end EB93
