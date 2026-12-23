import FiveNear
import Mathlib.Analysis.Real.Pi.Bounds

open Set Matrix BigOperators

namespace EB93

private theorem cos_one_third_ge : (9447:ℝ)/10000 ≤ Real.cos (1/3) := by
  have hder (x : ℝ) : HasDerivAt
      (fun y : ℝ => Real.cos y - (1-y^2/2+y^4/24-y^6/720))
      (-Real.sin x+x-x^3/6+x^5/120) x := by
    have h := (Real.hasDerivAt_cos x).sub
      (((((hasDerivAt_id x).pow 2).div_const 2).const_sub 1).add
        (((hasDerivAt_id x).pow 4).div_const 24) |>.sub
        (((hasDerivAt_id x).pow 6).div_const 720))
    convert h using 1
    · rfl
    · norm_num; ring
  have hsin (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/3)) :
      Real.sin x ≤ x-x^3/6+x^5/120 := by
    let f := fun y : ℝ => y-y^3/6+y^5/120-Real.sin y
    have hf (y : ℝ) : HasDerivAt f (1-y^2/2+y^4/24-Real.cos y) y := by
      have h := (((hasDerivAt_id y).sub (((hasDerivAt_id y).pow 3).div_const 6)).add
        (((hasDerivAt_id y).pow 5).div_const 120)).sub (Real.hasDerivAt_sin y)
      convert h using 1
      · rfl
      · norm_num; ring
    have hf' : MonotoneOn f (Icc (0:ℝ) (1/3)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun y _ => (hf y).continuousAt.continuousWithinAt)
        (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
      intro y hy
      rw [(hf y).deriv]
      have hy' : y ∈ Icc (0:ℝ) (1/3) := interior_subset hy
      let g := fun z : ℝ => 1-z^2/2+z^4/24-Real.cos z
      have hg (z : ℝ) : HasDerivAt g (-z+z^3/6+Real.sin z) z := by
        have h := (((((hasDerivAt_id z).pow 2).div_const 2).const_sub 1).add
          (((hasDerivAt_id z).pow 4).div_const 24)).sub (Real.hasDerivAt_cos z)
        convert h using 1
        · rfl
        · norm_num; ring
      have hg' : MonotoneOn g (Icc (0:ℝ) (1/3)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun z _ => (hg z).continuousAt.continuousWithinAt)
          (fun z _ => (hg z).differentiableAt.differentiableWithinAt)
        intro z hz
        rw [(hg z).deriv]
        have hz' : z ∈ Icc (0:ℝ) (1/3) := interior_subset hz
        linarith only [Real.sin_ge_sub_cube hz'.1]
      have hgz := hg' (show (0:ℝ) ∈ Icc (0:ℝ) (1/3) by constructor <;> norm_num) hy' hy'.1
      simpa [g] using hgz
    have hfx := hf' (show (0:ℝ) ∈ Icc (0:ℝ) (1/3) by constructor <;> norm_num) hx hx.1
    simpa [f,sub_nonneg] using hfx
  have hm : MonotoneOn (fun y : ℝ => Real.cos y - (1-y^2/2+y^4/24-y^6/720))
      (Icc (0:ℝ) (1/3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y _ => (hder y).continuousAt.continuousWithinAt)
      (fun y _ => (hder y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [(hder y).deriv]
    linarith only [hsin y (interior_subset hy)]
  have hn := hm (show (0:ℝ) ∈ Icc (0:ℝ) (1/3) by constructor <;> norm_num)
    (show (1:ℝ)/3 ∈ Icc (0:ℝ) (1/3) by constructor <;> norm_num) (by norm_num)
  norm_num at hn
  linarith only [hn]

theorem five_close_pair_one_third : FiveClosePairBound 5 (1/3) := by
  intro t ht htl
  have hc : (9447:ℝ)/10000 ≤ Real.cos t := cos_one_third_ge.trans
    (Real.cos_le_cos_of_nonneg_of_le_pi ht (by linarith only [Real.pi_gt_d20]) htl)
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9447/10000) hc 10
  have hh : ((9447:ℝ)/10000)^10 ≤ (Real.cos t ^ 5)^2 := by
    rwa [← pow_mul, show 5*2=10 by decide]
  have hsq : Real.sqrt (1-(Real.cos t ^ 5)^2) ≤ (6587:ℝ)/10000 := by
    apply Real.sqrt_le_iff.2
    exact ⟨by norm_num, by nlinarith only [hh]⟩
  have h2 : (14142:ℝ)/10000 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have h5 : (22360:ℝ)/10000 ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hlo : (1:ℝ)/2+14142/40000+22360/200000 ≤ 1/2+Real.sqrt 2/4+Real.sqrt 5/20 := by
    linarith only [h2,h5]
  have hreg := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2+14142/40000+22360/200000) hlo 2
  rw [five_reference_trace_five]
  nlinarith only [hsq,hreg]

theorem five_cutoff_residual_consumer
    (h : FiveSeparatedTraceBound 5 (1/3)) : FrozenFive 5 :=
  frozen_five_of_gap_bounds 5 (1/3) h five_close_pair_one_third

end EB93
