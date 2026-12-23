import FiveNear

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

private noncomputable def curvaturePeak (k : ℕ) : ℝ :=
  Real.arcsin (Real.sqrt (3*(k:ℝ)-2)/(k:ℝ))

private theorem curvaturePeak_data (k : ℕ) (hk : 3 ≤ k) :
    0 ≤ curvaturePeak k ∧ curvaturePeak k ≤ Real.pi/2 ∧
    Real.sin (curvaturePeak k) ^ 2 = (3*(k:ℝ)-2)/(k:ℝ)^2 := by
  have hkR : (3:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : (0:ℝ) < (k:ℝ) := by linarith only [hkR]
  have hr : 0 ≤ 3*(k:ℝ)-2 := by linarith only [hkR]
  have hs : Real.sqrt (3*(k:ℝ)-2) ≤ (k:ℝ) := Real.sqrt_le_iff.2
    ⟨hp.le,by nlinarith only [hkR,mul_nonneg hp.le (sub_nonneg.mpr hkR)]⟩
  have hs₀ : 0 ≤ Real.sqrt (3*(k:ℝ)-2)/(k:ℝ) := div_nonneg (Real.sqrt_nonneg _) hp.le
  have hs₁ := (div_le_one hp).2 hs
  unfold curvaturePeak
  refine ⟨Real.arcsin_nonneg.mpr hs₀,Real.arcsin_le_pi_div_two _,?_⟩
  rw [Real.sin_arcsin (by linarith only [hs₀]) hs₁,div_pow,Real.sq_sqrt hr]

private theorem curvaturePrefactor_nonneg (k : ℕ) {x : ℝ} (hx : x ∈ Icc 0 (Real.pi/2)) :
    0 ≤ (k:ℝ)*Real.cos x^(k-3)*Real.sin x := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans (by linarith only [Real.pi_pos]))
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (show -(Real.pi/2) ≤ x by linarith only [Real.pi_pos,hx.1]) hx.2
  positivity

private theorem curvature_prefactor_to_sign (k : ℕ) (hk : 3 ≤ k) (x : ℝ) :
    3*(k:ℝ)-2-(k:ℝ)^2*Real.sin x^2 =
      (k:ℝ)^2*(Real.sin (curvaturePeak k)^2-Real.sin x^2) := by
  rw [(curvaturePeak_data k hk).2.2]
  have hp : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp

private theorem curvature_inc (k : ℕ) (hk : 3 ≤ k) :
    MonotoneOn (angularCurvature k) (Icc 0 (curvaturePeak k)) := by
  obtain ⟨_,hP,_⟩ := curvaturePeak_data k hk
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ => (angular_third k hk x).continuousAt.continuousWithinAt)
    (fun x _ => (angular_third k hk x).differentiableAt.differentiableWithinAt)
  intro x hx
  have hv : x ∈ Icc 0 (curvaturePeak k) := interior_subset hx
  have hw : x ∈ Icc 0 (Real.pi/2) := ⟨hv.1,hv.2.trans hP⟩
  have hS := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ x by linarith only [Real.pi_pos,hv.1]) hP hv.2
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hv.1 (hw.2.trans (by linarith only [Real.pi_pos]))
  rw [(angular_third k hk x).deriv,curvature_prefactor_to_sign k hk]
  exact mul_nonneg (curvaturePrefactor_nonneg k hw)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ hs hS 2)))

private theorem curvature_dec (k : ℕ) (hk : 3 ≤ k) :
    AntitoneOn (angularCurvature k) (Icc (curvaturePeak k) (Real.pi/2)) := by
  obtain ⟨hP,hP',_⟩ := curvaturePeak_data k hk
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x _ => (angular_third k hk x).continuousAt.continuousWithinAt)
    (fun x _ => (angular_third k hk x).differentiableAt.differentiableWithinAt)
  intro x hx
  have hv : x ∈ Icc (curvaturePeak k) (Real.pi/2) := interior_subset hx
  have hw : x ∈ Icc 0 (Real.pi/2) := ⟨hP.trans hv.1,hv.2⟩
  have hS := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2) ≤ curvaturePeak k by linarith only [Real.pi_pos,hP]) hv.2 hv.1
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hP (hP'.trans (by linarith only [Real.pi_pos]))
  rw [(angular_third k hk x).deriv,curvature_prefactor_to_sign k hk]
  exact mul_nonpos_of_nonneg_of_nonpos (curvaturePrefactor_nonneg k hw)
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (pow_le_pow_left₀ hs hS 2)))

theorem copy_single_residual (k : ℕ) (hk : 3 ≤ k) {a m b A : ℝ}
    (h₀ : 0 ≤ a) (ha : a ≤ m) (hb : m ≤ b) (hπ : b ≤ Real.pi/2)
    (hc : 2*A ≤ angularCurvature k m)
    (hL : A*(a-m)^2 ≤ angularResidual k a m)
    (hR : A*(b-m)^2 ≤ angularResidual k b m) :
    ∀ x ∈ Icc a b, A*(x-m)^2 ≤ angularResidual k x m := by
  let f := fun x : ℝ => angularResidual k x m - A*(x-m)^2
  let D := fun x : ℝ => angularSlope k x - angularSlope k m - 2*A*(x-m)
  have hder (x : ℝ) : HasDerivAt f (D x) x := by
    have h := ((angular_deriv k x).sub_const (angularPower k m)).sub
      (((hasDerivAt_id x).sub_const m).const_mul (angularSlope k m))
    convert h.sub (((hasDerivAt_id x).sub_const m).pow 2 |>.const_mul A) using 1
    · rfl
    · norm_num [D]; ring
  have hder₂ (x : ℝ) : HasDerivAt D (angularCurvature k x-2*A) x := by
    convert ((angular_second k (by omega) x).sub_const (angularSlope k m)).sub
      (((hasDerivAt_id x).sub_const m).const_mul (2*A)) using 1
    · rfl
    · ring
  have hd : deriv f = D := funext fun x => (hder x).deriv
  have hconc (u v : ℝ) (h : ∀ x ∈ Ioo u v, angularCurvature k x ≤ 2*A) :
      ConcaveOn ℝ (Icc u v) f := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
      (fun x _ => (hder x).continuousAt.continuousWithinAt)
      (fun x _ => (hder x).differentiableAt.differentiableWithinAt)
    · rw [hd]
      exact fun x _ => (hder₂ x).differentiableAt.differentiableWithinAt
    · intro x hx
      change deriv (deriv f) x ≤ 0
      rw [hd,(hder₂ x).deriv]
      exact sub_nonpos.mpr (h x (by simpa only [interior_Icc] using hx))
  obtain ⟨L,R,_,hLm,hmR,_,hl,hm,hr⟩ :=
    unimodal_threshold (f := angularCurvature k)
      (continuous_iff_continuousAt.mpr fun x => (angular_third k hk x).continuousAt)
      (h₀.trans ha) (hb.trans hπ) (curvature_inc k hk) (curvature_dec k hk) hc
  have hmid : ConvexOn ℝ (Icc (max a L) (min R b)) f := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
      (fun x _ => (hder x).differentiableAt.differentiableWithinAt)
    · rw [hd]
      exact fun x _ => (hder₂ x).differentiableAt.differentiableWithinAt
    · intro x hx
      change 0 ≤ deriv (deriv f) x
      rw [hd,(hder₂ x).deriv]
      exact sub_nonneg.mpr (hm x ⟨(le_max_right _ _).trans hx.1,hx.2.trans (min_le_left _ _)⟩)
  have hleft : ConcaveOn ℝ (Icc a (max a L)) f := by
    apply hconc
    intro x hx
    exact hl x ⟨h₀.trans_lt hx.1,(lt_max_iff.mp hx.2).resolve_left (not_lt_of_gt hx.1)⟩
  have hright : ConcaveOn ℝ (Icc (min R b) b) f := by
    apply hconc
    intro x hx
    exact hr x ⟨(min_lt_iff.mp hx.1).resolve_right (not_lt_of_gt hx.2),hx.2.trans_le hπ⟩
  have hzero : f m = 0 := by simp [f,angularResidual]
  have ht : HasDerivAt f 0 m := by simpa [D] using hder m
  intro x hx
  exact sub_nonneg.mp (residual_nonnegative_of_three_intervals (f := f) (le_max_left _ _)
    (max_le ha hLm) (le_min hmR hb) (min_le_right _ _) hleft hmid hright
    (sub_nonneg.mpr hL) (sub_nonneg.mpr hR) hzero ht x hx)

theorem copy_pair_residual (k : ℕ) (hk : 3 ≤ k) {a m b B : ℝ}
    (ha₀ : 0 ≤ a) (haπ : a ≤ Real.pi/2) (hm : m ∈ Icc a b)
    (hs : (3*(k:ℝ)-2)/(k:ℝ)^2 ≤ Real.sin a^2)
    (hc : angularCurvature k a ≤ 2*B)
    (htail : ∀ x ∈ Icc (Real.pi/2) b, angularCurvature k x ≤ 2*B) :
    ∀ x ∈ Icc a b, angularResidual k x m ≤ B*(x-m)^2 := by
  have hp : curvaturePeak k ≤ a := by
    obtain ⟨hp₀,hp₁,hp₂⟩ := curvaturePeak_data k hk
    by_contra! hn
    have hpA := Real.strictMonoOn_sin
      (show a ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith only [Real.pi_pos,ha₀],haπ⟩)
      (show curvaturePeak k ∈ Icc (-(Real.pi/2)) (Real.pi/2) from
        ⟨by linarith only [Real.pi_pos,hp₀],hp₁⟩) hn
    have hn₀ := Real.sin_nonneg_of_nonneg_of_le_pi ha₀ (haπ.trans (by linarith only [Real.pi_pos]))
    have hh := pow_lt_pow_left₀ hpA hn₀ (show (2:ℕ) ≠ 0 by decide)
    exact (not_lt_of_ge (hp₂ ▸ hs)) hh
  apply angular_quadratic_upper_of_curvature k (by omega) hm
  intro x hx
  by_cases h : x ≤ Real.pi/2
  · exact (curvature_dec k hk ⟨hp,haπ⟩ ⟨hp.trans hx.1,h⟩ hx.1).trans hc
  · exact htail x ⟨le_of_not_ge h,hx.2⟩

end EB93
