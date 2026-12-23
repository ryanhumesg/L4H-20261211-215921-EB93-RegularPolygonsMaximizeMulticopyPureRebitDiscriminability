import FiveLocal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Set Matrix BigOperators

namespace EB93

theorem angular_quadratic_upper_of_curvature (k : ℕ) (hk : 2 ≤ k) {a b m A : ℝ}
    (hm : m ∈ Icc a b) (hA : ∀ x ∈ Icc a b, angularCurvature k x ≤ 2*A) :
    ∀ x ∈ Icc a b, angularResidual k x m ≤ A*(x-m)^2 := by
  let f := fun x => A*(x-m)^2 - angularResidual k x m
  let f' := fun x => 2*A*(x-m) - (angularSlope k x - angularSlope k m)
  have hder (x : ℝ) : HasDerivAt f (f' x) x := by
    have h := ((angular_deriv k x).sub_const (angularPower k m)).sub
      (((hasDerivAt_id x).sub_const m).const_mul (angularSlope k m))
    convert (((hasDerivAt_id x).sub_const m).pow 2 |>.const_mul A).sub h using 1
    · rfl
    · simp only [f', id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      ring
  have hder₂ (x : ℝ) : HasDerivAt f' (2*A-angularCurvature k x) x := by
    convert (((hasDerivAt_id x).sub_const m).const_mul (2*A)).sub
      ((angular_second k hk x).sub_const (angularSlope k m)) using 1
    · rfl
    · ring
  have hf' : deriv f = f' := funext fun x => (hder x).deriv
  have hf : ConvexOn ℝ (Icc a b) f := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
      (fun x _ => (hder x).differentiableAt.differentiableWithinAt)
    · rw [hf']
      exact fun x _ => (hder₂ x).differentiableAt.differentiableWithinAt
    · intro x hx
      change 0 ≤ deriv (deriv f) x
      rw [hf', (hder₂ x).deriv]
      exact sub_nonneg.mpr (hA x hx)
  have hz : f m = 0 := by simp [f,angularResidual]
  have ht : HasDerivAt f 0 m := by simpa [f'] using hder m
  intro x hx
  rcases lt_trichotomy m x with hl | rfl | hr
  · have hd := hf.le_slope_of_hasDerivAt hm hx hl ht
    rw [slope_def_field,hz,sub_zero] at hd
    have hlf := (le_div_iff₀ (sub_pos.mpr hl)).mp hd
    simpa [f, sub_nonneg] using hlf
  · simp [angularResidual]
  · have hd := hf.slope_le_of_hasDerivAt hx hm hr ht
    rw [slope_def_field,hz,zero_sub] at hd
    have hrf := (div_le_iff₀ (sub_pos.mpr hr)).mp hd
    have hh : 0 ≤ f x := by linarith only [hrf]
    exact sub_nonneg.mp (show 0 ≤ A*(x-m)^2-angularResidual k x m from hh)

private theorem cos_centers :
    (809:ℝ)/1000 ≤ pentagonCos ∧ pentagonCos ≤ 81/100 ∧
    (309:ℝ)/1000 ≤ pentagonCosTwo ∧ pentagonCosTwo ≤ 31/100 := by
  have hl : (2236:ℝ)/1000 ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hu : Real.sqrt 5 ≤ (224:ℝ)/100 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [pentagonCos_eq,pentagonCosTwo_eq]
  exact ⟨by linarith only [hl],by linarith only [hu],by linarith only [hl],by linarith only [hu]⟩

private theorem near_single_cos {x : ℝ} (hx : |x-Real.pi/5| ≤ 1/100) :
    (799:ℝ)/1000 ≤ Real.cos x ∧ Real.cos x ≤ 82/100 := by
  have h := abs_le.mp ((Real.abs_cos_sub_cos_le x (Real.pi/5)).trans hx)
  obtain ⟨hl,hu,_,_⟩ := cos_centers
  change (809:ℝ)/1000 ≤ Real.cos (Real.pi/5) at hl
  change Real.cos (Real.pi/5) ≤ 81/100 at hu
  exact ⟨by linarith only [h.1,hl],by linarith only [h.2,hu]⟩

private theorem near_pair_cos {x : ℝ} (hx : |x-2*(Real.pi/5)| ≤ 1/50) :
    (289:ℝ)/1000 ≤ Real.cos x ∧ Real.cos x ≤ 33/100 := by
  have h := abs_le.mp ((Real.abs_cos_sub_cos_le x (2*(Real.pi/5))).trans hx)
  obtain ⟨_,_,hl,hu⟩ := cos_centers
  change (309:ℝ)/1000 ≤ Real.cos (2*(Real.pi/5)) at hl
  change Real.cos (2*(Real.pi/5)) ≤ 31/100 at hu
  exact ⟨by linarith only [h.1,hl],by linarith only [h.2,hu]⟩

private theorem curvature_five (x : ℝ) :
    angularCurvature 5 x = 5*Real.cos x^3*(4-5*Real.cos x^2) := by
  unfold angularCurvature
  norm_num
  left
  linarith only [Real.sin_sq_add_cos_sq x]

theorem five_single_curvature_near {x : ℝ} (hx : |x-Real.pi/5| ≤ 1/100) :
    (3:ℝ)/2 ≤ angularCurvature 5 x := by
  rw [curvature_five]
  obtain ⟨hl,hu⟩ := near_single_cos hx
  have hp : 0 ≤ Real.cos x := (by norm_num : (0:ℝ) ≤ 799/1000).trans hl
  have hsq := pow_le_pow_left₀ hp hu 2
  have hcube := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 799/1000) hl 3
  have hf : 4-5*((82:ℝ)/100)^2 ≤ 4-5*Real.cos x^2 := by linarith only [hsq]
  have h := (mul_le_mul_of_nonneg_right hcube
    (by norm_num : 0 ≤ 4-5*((82:ℝ)/100)^2)).trans
    (mul_le_mul_of_nonneg_left hf (pow_nonneg hp 3))
  linarith only [h]

theorem five_pair_curvature_near {x : ℝ} (hx : |x-2*(Real.pi/5)| ≤ 1/50) :
    angularCurvature 5 x ≤ 1 := by
  rw [curvature_five]
  obtain ⟨hl,hu⟩ := near_pair_cos hx
  have hp : 0 ≤ Real.cos x := (by norm_num : (0:ℝ) ≤ 289/1000).trans hl
  have hcube := pow_le_pow_left₀ hp hu 3
  have hA := mul_le_mul_of_nonneg_left
    (show 4-5*Real.cos x^2 ≤ 4 by nlinarith only [sq_nonneg (Real.cos x)])
    (pow_nonneg hp 3)
  have h := hA.trans (mul_le_mul_of_nonneg_right hcube (by norm_num : (0:ℝ) ≤ 4))
  linarith only [h]

theorem five_local_separated_trace (g : Fin 5 → ℝ) (hsum : ∑ i,g i = Real.pi)
    (hbox : ∀ i, |g i-Real.pi/5| ≤ 1/100) : fiveGapTrace 5 g ≤ fiveReferenceTrace 5 := by
  let m := Real.pi/5
  have hsum' : ∑ i,g i = 5*m := by rw [hsum]; dsimp [m]; ring
  have hpair (i : Fin 5) : |g i+g (i+1)-2*m| ≤ 1/50 := by
    have hi := abs_le.mp (hbox i)
    have hj := abs_le.mp (hbox (i+1))
    change -(1/100 : ℝ) ≤ g i - m ∧ g i - m ≤ 1/100 at hi
    change -(1/100 : ℝ) ≤ g (i+1) - m ∧ g (i+1) - m ≤ 1/100 at hj
    exact abs_le.mpr ⟨by linarith only [hi.1,hj.1],by linarith only [hi.2,hj.2]⟩
  have hlower (i : Fin 5) : (3/4:ℝ)*(g i-m)^2 ≤ angularResidual 5 (g i) m := by
    apply angular_quadratic_lower_of_curvature 5 (by decide)
      (a := m-1/100) (b := m+1/100) (by constructor <;> linarith)
    · intro x hx
      have hx' : |x-m| ≤ 1/100 := abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
      linarith only [five_single_curvature_near hx']
    · have hh := abs_le.mp (hbox i)
      change -(1/100 : ℝ) ≤ g i - m ∧ g i - m ≤ 1/100 at hh
      exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  have hupper (i : Fin 5) :
      angularResidual 5 (g i+g (i+1)) (2*m) ≤ (1/2:ℝ)*(g i+g (i+1)-2*m)^2 := by
    apply angular_quadratic_upper_of_curvature 5 (by decide)
      (a := 2*m-1/50) (b := 2*m+1/50) (by constructor <;> linarith)
    · intro x hx
      have hx' : |x-2*m| ≤ 1/50 := abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
      linarith only [five_pair_curvature_near hx']
    · have hh := abs_le.mp (hpair i)
      exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  obtain ⟨ha,hab⟩ := five_residual_comparison 5 g hsum' (A := 3/4) (B := 1/2) (r := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlower hupper
  let a := gapMean 5 g
  let b := pairMean 5 g
  have hbounds (u : Fin 5 → ℝ) {d : ℝ} (hu : ∀ i, 0 ≤ u i ∧ u i ≤ d) :
      0 ≤ (∑ i,u i)/5 ∧ (∑ i,u i)/5 ≤ d := by
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hu i).1) (by norm_num), ?_⟩
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hu i).2)
    norm_num [nsmul_eq_mul] at h
    linarith only [h]
  have haC : 0 ≤ a ∧ a ≤ 38/100 := hbounds _ (fun i => by
    obtain ⟨hl,hu⟩ := near_single_cos (hbox i)
    have hh : 0 ≤ Real.cos (g i) := by linarith only [hl]
    exact ⟨pow_nonneg hh _, (pow_le_pow_left₀ hh hu 5).trans (by norm_num)⟩)
  have hbC : 0 ≤ b ∧ b ≤ 1/100 := hbounds _ (fun i => by
    obtain ⟨hl,hu⟩ := near_pair_cos (hpair i)
    have hh : 0 ≤ Real.cos (g i+g (i+1)) := by linarith only [hl]
    exact ⟨pow_nonneg hh _, (pow_le_pow_left₀ hh hu 5).trans (by norm_num)⟩)
  unfold fiveGapTrace
  rw [show fiveParity 5 = -1 by norm_num [fiveParity]]
  obtain ⟨hc₀,hc₁,hd₀,hd₁⟩ := cos_centers
  apply five_trace_le_of_two_gap_means (a := a) (b := b)
  · exact ha
  · change b - angularPower 5 (2*m) ≤ 2 * (a - angularPower 5 m)
    change (1/2 : ℝ) * (b - angularPower 5 (2*m)) ≤ a - angularPower 5 m at hab
    linarith only [hab]
  · change 0 ≤ 1+2*pentagonCos*a+2*pentagonCosTwo*b
    have hca := mul_nonneg (show 0 ≤ pentagonCos by linarith only [hc₀]) haC.1
    have hdb := mul_nonneg (show 0 ≤ pentagonCosTwo by linarith only [hd₀]) hbC.1
    linarith only [hca,hdb]
  · change 0 ≤ 1-2*pentagonCosTwo*a-2*pentagonCos*b
    have hda := mul_le_mul hd₁ haC.2 haC.1 (by norm_num)
    have hcb := mul_le_mul hc₁ hbC.2 hbC.1 (by norm_num)
    linarith only [hda,hcb]
  · change 0 ≤ 1-2*a+2*b
    linarith only [haC.2,hbC.1]

end EB93
