
import CopyResidual
import SevenCosBound

open Set

namespace EB93

/-- The rational multiples of π used by the six finite cases. -/
noncomputable def middleCut (k : ℕ) : ℝ :=
  (if k = 8 then 14 else if k ≤ 10 then 15 else 16) * Real.pi / 100

noncomputable def middleHigh (k : ℕ) : ℝ := Real.pi-4*middleCut k
noncomputable def middlePairHigh (k : ℕ) : ℝ := Real.pi-3*middleCut k

private theorem middle_center_sine :
    (5877:ℝ)/10000 ≤ Real.sin sixMean ∧ Real.sin sixMean ≤ 5879/10000 := by
  obtain ⟨hcL,hcU,_,_⟩ := sixCosBounds
  have hc0 : 0 ≤ pentagonCos := by linarith only [hcL]
  have hc₂L := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤80901/100000) hcL 2
  have hc₂U := pow_le_pow_left₀ hc0 hcU 2
  change (80901/100000:ℝ)^2 ≤ Real.cos sixMean^2 at hc₂L
  change Real.cos sixMean^2 ≤ (80902/100000:ℝ)^2 at hc₂U
  have hs := Real.sin_sq_add_cos_sq sixMean
  have hp : 0 ≤ Real.sin sixMean := Real.sin_nonneg_of_nonneg_of_le_pi
    (by unfold sixMean; positivity) (by unfold sixMean; linarith only [Real.pi_pos])
  have hl := Real.sqrt_le_sqrt (show ((5877:ℝ)/10000)^2 ≤ Real.sin sixMean^2 by linarith only [hc₂U,hs])
  have hu := Real.sqrt_le_sqrt (show Real.sin sixMean^2 ≤ ((5879:ℝ)/10000)^2 by linarith only [hc₂L,hs])
  exact ⟨by simpa only [Real.sqrt_sq hp,Real.sqrt_sq (by norm_num : (0:ℝ)≤5877/10000)] using hl,
    by simpa only [Real.sqrt_sq hp,Real.sqrt_sq (by norm_num : (0:ℝ)≤5879/10000)] using hu⟩

private theorem center_power_upper (k : ℕ) :
    angularPower k sixMean ≤ ((80902:ℝ)/100000)^k := by
  change pentagonCos^k ≤ _
  exact pow_le_pow_left₀ (by linarith only [sixCosBounds.1]) sixCosBounds.2.1 k

private theorem center_slope_bounds (k : ℕ) :
    (k:ℝ)*(80901/100000)^(k-1)*(5877/10000) ≤ -angularSlope k sixMean ∧
    -angularSlope k sixMean ≤ (k:ℝ)*(80902/100000)^(k-1)*(5879/10000) := by
  have h0 : 0 ≤ pentagonCos := by linarith only [sixCosBounds.1]
  have hp₀ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤80901/100000) sixCosBounds.1 (k-1)
  have hp₁ := pow_le_pow_left₀ h0 sixCosBounds.2.1 (k-1)
  unfold angularSlope
  change _ ≤ -(-(k:ℝ)*pentagonCos^(k-1)*Real.sin sixMean) ∧
    -(-(k:ℝ)*pentagonCos^(k-1)*Real.sin sixMean) ≤ _
  have ha := mul_le_mul (mul_le_mul_of_nonneg_left hp₀ (Nat.cast_nonneg k)) middle_center_sine.1
    (by norm_num) (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg h0 _))
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left hp₁ (Nat.cast_nonneg k)) middle_center_sine.2
    (by linarith only [middle_center_sine.1]) (by positivity)
  exact ⟨by simpa only [neg_mul,neg_neg] using ha,by simpa only [neg_mul,neg_neg] using hb⟩

private theorem finite_center_curvature (k : ℕ) (hk : 8 ≤ k) (hK : k ≤ 13) :
    9/5 ≤ angularCurvature k sixMean := by
  have hcos : 0 ≤ pentagonCos := by linarith only [sixCosBounds.1]
  have hsin : (5877/10000:ℝ)^2 ≤ Real.sin sixMean^2 :=
    pow_le_pow_left₀ (by norm_num) middle_center_sine.1 2
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤80901/100000) sixCosBounds.1 (k-2)
  have hkR : (8:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hb : 0 ≤ (k:ℝ)*(5877/10000)^2-1 := by linarith only [hkR]
  have hmul := mul_le_mul
    (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg k))
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hsin (Nat.cast_nonneg k)) 1) hb
    (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hcos _))
  change _ ≤ angularCurvature k sixMean at hmul
  apply le_trans _ hmul
  interval_cases k <;> norm_num

private theorem cos_interval {x tL tU cL cU : ℝ}
    (htL : tL ≤ x) (htU : x ≤ tU) (h0 : 0 ≤ tL) (hπ : tU ≤ Real.pi)
    (hl : cL ≤ 1-tU^2/2+tU^4/24-tU^6/720) (hu : 1-tL^2/2+tL^4/24 ≤ cU) :
    cL ≤ Real.cos x ∧ Real.cos x ≤ cU := by
  exact ⟨hl.trans ((cosine_taylor_lower (h0.trans (htL.trans htU))).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi (h0.trans htL) hπ htU)),
    (Real.cos_le_cos_of_nonneg_of_le_pi h0 (htU.trans hπ) htL).trans
      ((seven_cos_upper_taylor h0).trans hu)⟩

private theorem single_end_left (k : ℕ) {x C D : ℝ} (hC₀ : 0 ≤ C)
    (hC : C ≤ Real.cos x) (hD₀ : 0 ≤ sixMean-x) (hD : sixMean-x ≤ D)
    (hn : (9/10)*D^2 + (80902/100000:ℝ)^k +
      ((k:ℝ)*(80902/100000)^(k-1)*(5879/10000))*D ≤ C^k) :
    (9/10)*(x-sixMean)^2 ≤ angularResidual k x sixMean := by
  have h₁ := pow_le_pow_left₀ hC₀ hC k
  have h₂ := pow_le_pow_left₀ hD₀ hD 2
  have h₃ := mul_le_mul (center_slope_bounds k).2 hD hD₀ (by positivity :
    0 ≤ (k:ℝ)*(80902/100000)^(k-1)*(5879/10000))
  unfold angularResidual
  change _ ≤ Real.cos x^k - angularPower k sixMean - angularSlope k sixMean*(x-sixMean)
  nlinarith only [h₁,h₂,h₃,center_power_upper k,hn]

private theorem single_end_right (k : ℕ) {x C DL DU : ℝ} (hC₀ : 0 ≤ C)
    (hC : C ≤ Real.cos x) (hDL₀ : 0 ≤ DL) (hDL : DL ≤ x-sixMean) (hDU : x-sixMean ≤ DU)
    (hn : (9/10)*DU^2 + (80902/100000:ℝ)^k ≤
      C^k + ((k:ℝ)*(80901/100000)^(k-1)*(5877/10000))*DL) :
    (9/10)*(x-sixMean)^2 ≤ angularResidual k x sixMean := by
  have h₁ := pow_le_pow_left₀ hC₀ hC k
  have h₂ := pow_le_pow_left₀ (hDL₀.trans hDL) hDU 2
  have h₃ := mul_le_mul (center_slope_bounds k).1 hDL hDL₀ (by
    have he := (center_slope_bounds k).1
    exact (by positivity : (0:ℝ) ≤ (k:ℝ)*(80901/100000)^(k-1)*(5877/10000)).trans he)
  unfold angularResidual
  change _ ≤ Real.cos x^k - angularPower k sixMean - angularSlope k sixMean*(x-sixMean)
  nlinarith only [h₁,h₂,h₃,center_power_upper k,hn]

private theorem pair_left_data (k : ℕ) {x cL cU : ℝ}
    (hc0 : 0 ≤ cL) (hcL : cL ≤ Real.cos x) (hcU : Real.cos x ≤ cU)
    (hb : 0 ≤ (k:ℝ)*(1-cL^2)-1)
    (hs : (3*(k:ℝ)-2)/(k:ℝ)^2 ≤ 1-cU^2)
    (hu : (k:ℝ)*cU^(k-2)*((k:ℝ)*(1-cL^2)-1) ≤ 11/5) :
    (3*(k:ℝ)-2)/(k:ℝ)^2 ≤ Real.sin x^2 ∧ angularCurvature k x ≤ 11/5 := by
  have h0 := hc0.trans hcL
  have hl₂ := pow_le_pow_left₀ hc0 hcL 2
  have hu₂ := pow_le_pow_left₀ h0 hcU 2
  have hf := Real.sin_sq_add_cos_sq x
  have hpow := pow_le_pow_left₀ h0 hcU (k-2)
  have h₂ : (k:ℝ)*Real.sin x^2-1 ≤ (k:ℝ)*(1-cL^2)-1 :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left (by linarith only [hl₂,hf]) (Nat.cast_nonneg k)) 1
  have he := (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg h0 _))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg k)) hb)
  exact ⟨hs.trans (by linarith only [hu₂,hf]),he.trans hu⟩

private theorem pair_tail_upper (k : ℕ) (hk : 8 ≤ k) (hK : k ≤ 13) {x : ℝ}
    (hx : x ∈ Icc (Real.pi/2) (Real.pi/2+3/10)) : angularCurvature k x ≤ 11/5 := by
  have h1 : |x-Real.pi/2| ≤ (3:ℝ)/10 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith only [hx.2]
  have hc := (Real.abs_cos_sub_cos_le x (Real.pi/2)).trans h1
  rw [Real.cos_pi_div_two,sub_zero] at hc
  have hp := pow_le_pow_left₀ (abs_nonneg _) hc (k-2)
  have hsin : Real.sin x^2 ≤ 1 := by linarith only [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.cos x)]
  have hkR : (8:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hfactor : |(k:ℝ)*Real.sin x^2-1| ≤ (k:ℝ)-1 := by
    exact abs_le.mpr ⟨by linarith only [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg (Real.sin x)),hkR],
      sub_le_sub_right (mul_le_of_le_one_right (Nat.cast_nonneg k) hsin) 1⟩
  have hb : angularCurvature k x ≤ (k:ℝ)*((3:ℝ)/10)^(k-2)*((k:ℝ)-1) := by
    apply (le_abs_self _).trans
    unfold angularCurvature
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg k),abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg k)) hfactor
      (abs_nonneg _) (by positivity)
  apply hb.trans
  interval_cases k <;> norm_num

private theorem middle_endpoints_8 :
    ((9/10)*(middleCut 8-sixMean)^2 ≤ angularResidual 8 (middleCut 8) sixMean) ∧
    ((9/10)*(middleHigh 8-sixMean)^2 ≤ angularResidual 8 (middleHigh 8) sixMean) ∧
    ((3*(8:ℝ)-2)/(8:ℝ)^2 ≤ Real.sin (2*middleCut 8)^2) ∧
    angularCurvature 8 (2*middleCut 8) ≤ 11/5 := by
  have hLo : (9047:ℝ)/10000 ≤ Real.cos (middleCut 8) ∧
      Real.cos (middleCut 8) ≤ 9049/10000 :=
    cos_interval (tL := 4398/10000) (tU := 4399/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  have hHi : (1869:ℝ)/10000 ≤ Real.cos (middleHigh 8) ∧
      Real.cos (middleHigh 8) ≤ 1968/10000 :=
    cos_interval (tL := 13823/10000) (tU := 13824/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  have hPair : (6373:ℝ)/10000 ≤ Real.cos (2*middleCut 8) ∧
      Real.cos (2*middleCut 8) ≤ 6381/10000 :=
    cos_interval (tL := 8796/10000) (tU := 8797/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  obtain ⟨hs,hp⟩ := pair_left_data 8 (by norm_num : (0:ℝ)≤6373/10000)
    hPair.1 hPair.2 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_,?_,hs,hp⟩
  · exact single_end_left 8 (D := 1885/10000) (by norm_num) hLo.1
      (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
  · exact single_end_right 8 (DL := 7539/10000) (DU := 7540/10000)
      (by norm_num) hHi.1 (by norm_num)
      (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)

private theorem middle_endpoints_9 :
    ((9/10)*(middleCut 9-sixMean)^2 ≤ angularResidual 9 (middleCut 9) sixMean) ∧
    ((9/10)*(middleHigh 9-sixMean)^2 ≤ angularResidual 9 (middleHigh 9) sixMean) ∧
    ((3*(9:ℝ)-2)/(9:ℝ)^2 ≤ Real.sin (2*middleCut 9)^2) ∧
    angularCurvature 9 (2*middleCut 9) ≤ 11/5 := by
  have hLo : (8909:ℝ)/10000 ≤ Real.cos (middleCut 9) ∧
      Real.cos (middleCut 9) ≤ 8911/10000 :=
    cos_interval (tL := 4712/10000) (tU := 4713/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  have hHi : (3088:ℝ)/10000 ≤ Real.cos (middleHigh 9) ∧
      Real.cos (middleHigh 9) ≤ 3144/10000 :=
    cos_interval (tL := 12566/10000) (tU := 12567/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  have hPair : (5877:ℝ)/10000 ≤ Real.cos (2*middleCut 9) ∧
      Real.cos (2*middleCut 9) ≤ 5889/10000 :=
    cos_interval (tL := 9424/10000) (tU := 9425/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  obtain ⟨hs,hp⟩ := pair_left_data 9 (by norm_num : (0:ℝ)≤5877/10000)
    hPair.1 hPair.2 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_,?_,hs,hp⟩
  · exact single_end_left 9 (D := 1571/10000) (by norm_num) hLo.1
      (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
  · exact single_end_right 9 (DL := 6283/10000) (DU := 6284/10000)
      (by norm_num) hHi.1 (by norm_num)
      (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)

private theorem middle_endpoints_10 :
    ((9/10)*(middleCut 10-sixMean)^2 ≤ angularResidual 10 (middleCut 10) sixMean) ∧
    ((9/10)*(middleHigh 10-sixMean)^2 ≤ angularResidual 10 (middleHigh 10) sixMean) ∧
    ((3*(10:ℝ)-2)/(10:ℝ)^2 ≤ Real.sin (2*middleCut 10)^2) ∧
    angularCurvature 10 (2*middleCut 10) ≤ 11/5 := by
  have hLo : (8909:ℝ)/10000 ≤ Real.cos (middleCut 10) ∧
      Real.cos (middleCut 10) ≤ 8911/10000 :=
    cos_interval (tL := 4712/10000) (tU := 4713/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  have hHi : (3088:ℝ)/10000 ≤ Real.cos (middleHigh 10) ∧
      Real.cos (middleHigh 10) ≤ 3144/10000 :=
    cos_interval (tL := 12566/10000) (tU := 12567/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  have hPair : (5877:ℝ)/10000 ≤ Real.cos (2*middleCut 10) ∧
      Real.cos (2*middleCut 10) ≤ 5889/10000 :=
    cos_interval (tL := 9424/10000) (tU := 9425/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  obtain ⟨hs,hp⟩ := pair_left_data 10 (by norm_num : (0:ℝ)≤5877/10000)
    hPair.1 hPair.2 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_,?_,hs,hp⟩
  · exact single_end_left 10 (D := 1571/10000) (by norm_num) hLo.1
      (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
  · exact single_end_right 10 (DL := 6283/10000) (DU := 6284/10000)
      (by norm_num) hHi.1 (by norm_num)
      (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)

private theorem middle_endpoints_11 :
    ((9/10)*(middleCut 11-sixMean)^2 ≤ angularResidual 11 (middleCut 11) sixMean) ∧
    ((9/10)*(middleHigh 11-sixMean)^2 ≤ angularResidual 11 (middleHigh 11) sixMean) ∧
    ((3*(11:ℝ)-2)/(11:ℝ)^2 ≤ Real.sin (2*middleCut 11)^2) ∧
    angularCurvature 11 (2*middleCut 11) ≤ 11/5 := by
  have hLo : (8762:ℝ)/10000 ≤ Real.cos (middleCut 11) ∧
      Real.cos (middleCut 11) ≤ 8764/10000 :=
    cos_interval (tL := 5026/10000) (tU := 5027/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  have hHi : (4256:ℝ)/10000 ≤ Real.cos (middleHigh 11) ∧
      Real.cos (middleHigh 11) ≤ 4287/10000 :=
    cos_interval (tL := 11309/10000) (tU := 11310/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  have hPair : (5357:ℝ)/10000 ≤ Real.cos (2*middleCut 11) ∧
      Real.cos (2*middleCut 11) ≤ 5373/10000 :=
    cos_interval (tL := 10053/10000) (tU := 10054/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  obtain ⟨hs,hp⟩ := pair_left_data 11 (by norm_num : (0:ℝ)≤5357/10000)
    hPair.1 hPair.2 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_,?_,hs,hp⟩
  · exact single_end_left 11 (D := 1257/10000) (by norm_num) hLo.1
      (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
  · exact single_end_right 11 (DL := 5026/10000) (DU := 5027/10000)
      (by norm_num) hHi.1 (by norm_num)
      (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)

private theorem middle_endpoints_12 :
    ((9/10)*(middleCut 12-sixMean)^2 ≤ angularResidual 12 (middleCut 12) sixMean) ∧
    ((9/10)*(middleHigh 12-sixMean)^2 ≤ angularResidual 12 (middleHigh 12) sixMean) ∧
    ((3*(12:ℝ)-2)/(12:ℝ)^2 ≤ Real.sin (2*middleCut 12)^2) ∧
    angularCurvature 12 (2*middleCut 12) ≤ 11/5 := by
  have hLo : (8762:ℝ)/10000 ≤ Real.cos (middleCut 12) ∧
      Real.cos (middleCut 12) ≤ 8764/10000 :=
    cos_interval (tL := 5026/10000) (tU := 5027/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  have hHi : (4256:ℝ)/10000 ≤ Real.cos (middleHigh 12) ∧
      Real.cos (middleHigh 12) ≤ 4287/10000 :=
    cos_interval (tL := 11309/10000) (tU := 11310/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  have hPair : (5357:ℝ)/10000 ≤ Real.cos (2*middleCut 12) ∧
      Real.cos (2*middleCut 12) ≤ 5373/10000 :=
    cos_interval (tL := 10053/10000) (tU := 10054/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  obtain ⟨hs,hp⟩ := pair_left_data 12 (by norm_num : (0:ℝ)≤5357/10000)
    hPair.1 hPair.2 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_,?_,hs,hp⟩
  · exact single_end_left 12 (D := 1257/10000) (by norm_num) hLo.1
      (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
  · exact single_end_right 12 (DL := 5026/10000) (DU := 5027/10000)
      (by norm_num) hHi.1 (by norm_num)
      (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)

private theorem middle_endpoints_13 :
    ((9/10)*(middleCut 13-sixMean)^2 ≤ angularResidual 13 (middleCut 13) sixMean) ∧
    ((9/10)*(middleHigh 13-sixMean)^2 ≤ angularResidual 13 (middleHigh 13) sixMean) ∧
    ((3*(13:ℝ)-2)/(13:ℝ)^2 ≤ Real.sin (2*middleCut 13)^2) ∧
    angularCurvature 13 (2*middleCut 13) ≤ 11/5 := by
  have hLo : (8762:ℝ)/10000 ≤ Real.cos (middleCut 13) ∧
      Real.cos (middleCut 13) ≤ 8764/10000 :=
    cos_interval (tL := 5026/10000) (tU := 5027/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  have hHi : (4256:ℝ)/10000 ≤ Real.cos (middleHigh 13) ∧
      Real.cos (middleHigh 13) ≤ 4287/10000 :=
    cos_interval (tL := 11309/10000) (tU := 11310/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  have hPair : (5357:ℝ)/10000 ≤ Real.cos (2*middleCut 13) ∧
      Real.cos (2*middleCut 13) ≤ 5373/10000 :=
    cos_interval (tL := 10053/10000) (tU := 10054/10000)
      (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [middleHigh,middleCut]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
      (by linarith only [Real.pi_gt_d20]) (by norm_num) (by norm_num)
  obtain ⟨hs,hp⟩ := pair_left_data 13 (by norm_num : (0:ℝ)≤5357/10000)
    hPair.1 hPair.2 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_,?_,hs,hp⟩
  · exact single_end_left 13 (D := 1257/10000) (by norm_num) hLo.1
      (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)
  · exact single_end_right 13 (DL := 5026/10000) (DU := 5027/10000)
      (by norm_num) hHi.1 (by norm_num)
      (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num [sixMean,middleCut,middleHigh]; linarith only [Real.pi_gt_d20,Real.pi_lt_d20]) (by norm_num)

private theorem middle_endpoint_data (k : ℕ) (hk : 8 ≤ k) (hK : k ≤ 13) :
    ((9/10)*(middleCut k-sixMean)^2 ≤ angularResidual k (middleCut k) sixMean) ∧
    ((9/10)*(middleHigh k-sixMean)^2 ≤ angularResidual k (middleHigh k) sixMean) ∧
    ((3*(k:ℝ)-2)/(k:ℝ)^2 ≤ Real.sin (2*middleCut k)^2) ∧
    angularCurvature k (2*middleCut k) ≤ 11/5 := by
  interval_cases k
  · exact middle_endpoints_8
  · exact middle_endpoints_9
  · exact middle_endpoints_10
  · exact middle_endpoints_11
  · exact middle_endpoints_12
  · exact middle_endpoints_13

theorem middle_single_residual (k : ℕ) (hk : 8 ≤ k) (hK : k ≤ 13) {x : ℝ}
    (hx : x ∈ Icc (middleCut k) (middleHigh k)) :
    (9/10)*(x-sixMean)^2 ≤ angularResidual k x sixMean := by
  obtain ⟨hL,hR,_,_⟩ := middle_endpoint_data k hk hK
  apply copy_single_residual k (by omega) _ _ _ _ _ hL hR x hx
  · interval_cases k <;> norm_num [middleCut] <;> linarith only [Real.pi_pos]
  · interval_cases k <;> norm_num [middleCut,sixMean] <;> linarith only [Real.pi_pos]
  · interval_cases k <;> norm_num [middleHigh,middleCut,sixMean] <;> linarith only [Real.pi_pos]
  · interval_cases k <;> norm_num [middleHigh,middleCut] <;> linarith only [Real.pi_pos]
  · linarith only [finite_center_curvature k hk hK]

theorem middle_pair_residual (k : ℕ) (hk : 8 ≤ k) (hK : k ≤ 13) {x : ℝ}
    (hx : x ∈ Icc (2*middleCut k) (middlePairHigh k)) :
    angularResidual k x (2*sixMean) ≤ (11/10)*(x-2*sixMean)^2 := by
  obtain ⟨_,_,hs,hp⟩ := middle_endpoint_data k hk hK
  apply copy_pair_residual k (by omega) _ _ _ hs (by linarith only [hp]) _ x hx
  · interval_cases k <;> norm_num [middleCut] <;> linarith only [Real.pi_pos]
  · interval_cases k <;> norm_num [middleCut] <;> linarith only [Real.pi_pos]
  · constructor <;> (interval_cases k <;> norm_num [middlePairHigh,middleCut,sixMean] <;>
      linarith only [Real.pi_pos])
  · intro y hy
    have hq : middlePairHigh k ≤ Real.pi/2+3/10 := by
      interval_cases k <;> norm_num [middlePairHigh,middleCut] <;>
        linarith only [Real.pi_lt_d20,Real.pi_pos]
    linarith only [pair_tail_upper k hk hK ⟨hy.1,hy.2.trans hq⟩]

end EB93
