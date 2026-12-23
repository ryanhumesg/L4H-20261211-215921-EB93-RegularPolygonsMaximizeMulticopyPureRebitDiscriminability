import SixAngularBounds

open Set

namespace EB93

theorem seven_cos_upper_taylor {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1-x^2/2+x^4/24 := by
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

end EB93
