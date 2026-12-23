import GapQuadratic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set

namespace EB93

noncomputable def angularCurvature (k : ℕ) (x : ℝ) : ℝ :=
  (k : ℝ) * Real.cos x^(k-2) * ((k : ℝ) * Real.sin x^2-1)

theorem angular_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (angularPower k) (angularSlope k x) x := by
  convert (Real.hasDerivAt_cos x).pow k using 1
  · rfl
  · unfold angularSlope
    ring

theorem angular_second (k : ℕ) (hk : 2 ≤ k) (x : ℝ) :
    HasDerivAt (angularSlope k) (angularCurvature k x) x := by
  have h := (((Real.hasDerivAt_cos x).pow (k-1)).const_mul (-(k:ℝ))).mul
    (Real.hasDerivAt_sin x)
  convert h using 1
  · rfl
  · unfold angularCurvature
    have h₁ : k-1-1 = k-2 := by omega
    have h₂ : k-1 = k-2+1 := by omega
    have h₃ : ((k-1 : ℕ) : ℝ) = (k:ℝ)-1 := by simpa using (Nat.cast_sub (R := ℝ) (show 1 ≤ k by omega))
    simp only [Pi.pow_apply] 
    rw [h₁, h₃, h₂, pow_succ]
    linear_combination (norm := ring) ((k:ℝ) * Real.cos x^(k-2)) * (Real.sin_sq_add_cos_sq x)

theorem angular_third (k : ℕ) (hk : 3 ≤ k) (x : ℝ) :
    HasDerivAt (angularCurvature k)
      ((k:ℝ) * Real.cos x^(k-3) * Real.sin x *
        (3*(k:ℝ)-2-(k:ℝ)^2*Real.sin x^2)) x := by
  have h := (((Real.hasDerivAt_cos x).pow (k-2)).const_mul (k:ℝ)).mul
    ((((Real.hasDerivAt_sin x).pow 2).const_mul (k:ℝ)).sub_const 1)
  convert h using 1
  · rfl
  · have h₁ : k-2-1 = k-3 := by omega
    have h₂ : k-2 = k-3+1 := by omega
    have h₃ : ((k-2 : ℕ) : ℝ) = (k:ℝ)-2 := Nat.cast_sub (show 2 ≤ k by omega)
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [h₃, h₁, h₂, pow_succ]
    linear_combination (norm := ring) (-2*(k:ℝ)^2 * Real.cos x^(k-3)*Real.sin x) *
      (Real.sin_sq_add_cos_sq x)

private theorem convex_nonnegative_of_tangent {f : ℝ → ℝ} {D : Set ℝ}
    {m x : ℝ} (h : ConvexOn ℝ D f) (hm : m ∈ D) (hx : x ∈ D)
    (hval : f m = 0) (hder : HasDerivAt f 0 m) : 0 ≤ f x := by
  rcases lt_trichotomy m x with hmx | rfl | hxm
  · have hh := h.le_slope_of_hasDerivAt hm hx hmx hder
    rw [slope_def_field, hval, sub_zero] at hh
    simpa only [zero_mul] using (le_div_iff₀ (sub_pos.mpr hmx)).mp hh
  · rw [hval]
  · have hh := h.slope_le_of_hasDerivAt hx hm hxm hder
    rw [slope_def_field, hval, zero_sub] at hh
    have hh' := (div_le_iff₀ (sub_pos.mpr hxm)).mp hh
    linarith only [hh']

theorem interval_nonnegative_of_concave {f : ℝ → ℝ} {a b x : ℝ}
    (hab : a ≤ b) (hx : x ∈ Icc a b) (hf : ConcaveOn ℝ (Icc a b) f)
    (ha : 0 ≤ f a) (hb : 0 ≤ f b) : 0 ≤ f x := by
  by_cases he : b = a
  · have h : x = a := le_antisymm (he ▸ hx.2) hx.1
    rwa [h]
  let t := (x-a)/(b-a)
  have hba : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm he))
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have ht' : t ≤ 1 := (div_le_one hba).2 (by linarith only [hx.2])
  have htx : (1-t)*a+t*b=x := by dsimp [t]; field_simp; ring
  have hc := hf.2 (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
    (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
    (sub_nonneg.mpr ht') ht (by ring : (1-t)+t=1)
  simp only [smul_eq_mul, htx] at hc
  exact (add_nonneg (mul_nonneg (sub_nonneg.mpr ht') ha) (mul_nonneg ht hb)).trans hc

/-- Two concave ends and a central convex interval with a zero tangent. -/
theorem residual_nonnegative_of_three_intervals {f : ℝ → ℝ} {a L m R b : ℝ}
    (haL : a ≤ L) (hLm : L ≤ m) (hmR : m ≤ R) (hRb : R ≤ b)
    (hc : ConcaveOn ℝ (Icc a L) f) (hmid : ConvexOn ℝ (Icc L R) f)
    (hd : ConcaveOn ℝ (Icc R b) f)
    (ha : 0 ≤ f a) (hb : 0 ≤ f b) (hz : f m = 0) (hm : HasDerivAt f 0 m) :
    ∀ x ∈ Icc a b, 0 ≤ f x := by
  have hf (x : ℝ) (hx : x ∈ Icc L R) : 0 ≤ f x :=
    convex_nonnegative_of_tangent hmid ⟨hLm,hmR⟩ hx hz hm
  have hL := hf L ⟨le_rfl,hLm.trans hmR⟩
  have hR := hf R ⟨hLm.trans hmR,le_rfl⟩
  intro x hx
  by_cases hl : x ≤ L
  · exact interval_nonnegative_of_concave haL ⟨hx.1,hl⟩ hc ha hL
  by_cases hr : R ≤ x
  · exact interval_nonnegative_of_concave hRb ⟨hr,hx.2⟩ hd hR hb
  exact hf x ⟨le_of_not_ge hl,le_of_not_ge hr⟩

theorem angular_quadratic_lower_of_curvature (k : ℕ) (hk : 2 ≤ k) {a b m A : ℝ}
    (hm : m ∈ Icc a b) (hA : ∀ x ∈ Icc a b, 2*A ≤ angularCurvature k x) :
    ∀ x ∈ Icc a b, A*(x-m)^2 ≤ angularResidual k x m := by
  let f := fun x => angularResidual k x m - A*(x-m)^2
  let f' := fun x => angularSlope k x - angularSlope k m - 2*A*(x-m)
  have hder (x : ℝ) : HasDerivAt f (f' x) x := by
    have h := ((angular_deriv k x).sub_const (angularPower k m)).sub
      (((hasDerivAt_id x).sub_const m).const_mul (angularSlope k m))
    convert h.sub (((hasDerivAt_id x).sub_const m).pow 2 |>.const_mul A) using 1
    · rfl
    · simp only [f', id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      ring
  have hder₂ (x : ℝ) : HasDerivAt f' (angularCurvature k x-2*A) x := by
    convert ((angular_second k hk x).sub_const (angularSlope k m)).sub
      (((hasDerivAt_id x).sub_const m).const_mul (2*A)) using 1
    · funext y
      simp only [f', Pi.sub_apply, id_eq]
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
  have h := convex_nonnegative_of_tangent hf hm hx hz ht
  exact sub_nonneg.mp (show 0 ≤ angularResidual k x m - A*(x-m)^2 from h)

end EB93
