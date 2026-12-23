import FiveOdd

open Matrix BigOperators
open scoped MatrixOrder

namespace EB93

private theorem rootPowers :
    let s := Real.sqrt 5
    s^2 = 5 ∧ s^3 = 5*s ∧ s^4 = 25 ∧ s^5 = 25*s ∧ s^6 = 125 := by
  let s := Real.sqrt 5
  have hs : s^2 = 5 := Real.sq_sqrt (by norm_num)
  have hp (n : ℕ) : s^(n+2) = 5*s^n := by rw [pow_add, hs, mul_comm]
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · simpa using hp 1
  · simpa [hs, show (5:ℝ)*5=25 by norm_num] using hp 2
  · rw [show (5 : ℕ) = 3+2 by decide, hp 3, show s^3 = 5*s by simpa using hp 1]
    ring
  · rw [show (6 : ℕ) = 4+2 by decide, hp 4, show s^4 = 25 by simpa [hs, show (5:ℝ)*5=25 by norm_num] using hp 2]
    norm_num

private theorem five_odd_roots_at_one :
    let a := pentagonCos
    let b := pentagonCosTwo
    1-2*a+2*b = 0 ∧ 1-2*b*a-2*a*b = 0 ∧ 1+2*a*a+2*b*b = 5/2 := by
  dsimp only
  rw [pentagonCos_eq, pentagonCosTwo_eq]
  refine ⟨by ring, ?_, ?_⟩ <;> nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]

theorem five_reference_trace_one : fiveReferenceTrace 1 = 2*Real.sqrt (5/2) := by
  have h := five_odd_roots_at_one
  dsimp only at h
  unfold fiveReferenceTrace
  simp only [fiveParity, pow_one, ← pentagonCos.eq_def, ← pentagonCosTwo.eq_def]
  rw [five_odd_sqrt_trace _ _ (by rw [h.1]) (by rw [h.2.1]) (by rw [h.2.2]; norm_num),
    h.1, h.2.1, h.2.2, Real.sqrt_zero, mul_zero, add_zero, zero_add]

private theorem five_odd_roots_at_five :
    let a := pentagonCos^5
    let b := pentagonCosTwo^5
    1-2*a+2*b = 5/16 ∧
      1-2*pentagonCosTwo*a-2*pentagonCos*b = 25/32 ∧
      1+2*pentagonCos*a+2*pentagonCosTwo*b = 25/16 := by
  dsimp only
  rw [pentagonCos_eq, pentagonCosTwo_eq]
  obtain ⟨h2,_,h4,_,h6⟩ := rootPowers
  refine ⟨?_, ?_, ?_⟩ <;> ring_nf <;> simp only [h2,h4,h6] <;> ring

theorem five_reference_trace_five :
    fiveReferenceTrace 5 / 5 = 1/2 + Real.sqrt 2/4 + Real.sqrt 5/20 := by
  have h := five_odd_roots_at_five
  dsimp only at h
  unfold fiveReferenceTrace
  rw [show fiveParity 5 = -1 by norm_num [fiveParity]]
  simp only [← pentagonCos.eq_def, ← pentagonCosTwo.eq_def]
  rw [five_odd_sqrt_trace _ _ (by rw [h.1]; norm_num) (by rw [h.2.1]; norm_num)
    (by rw [h.2.2]; norm_num), h.1, h.2.1, h.2.2]
  have h₁ : Real.sqrt (5/16) = Real.sqrt 5/4 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  have h₂ : Real.sqrt (25/32) = 5*Real.sqrt 2/8 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have h₃ : Real.sqrt (25/16) = 5/4 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  rw [h₁, h₂, h₃]
  ring

theorem five_copy_close_pair : FiveClosePairBound 5 (Real.pi/12) := by
  intro t ht htl
  have hc : Real.cos (Real.pi/12) ≤ Real.cos t :=
    Real.cos_le_cos_of_nonneg_of_le_pi ht (by linarith only [Real.pi_pos]) htl
  have hc0 : 0 ≤ Real.cos (Real.pi/12) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
  have hcos_sq : Real.cos (Real.pi/12)^2 = (2+Real.sqrt 3)/4 := by
    have h := Real.cos_two_mul (Real.pi/12)
    rw [show 2*(Real.pi/12) = Real.pi/6 by ring, Real.cos_pi_div_six] at h
    linarith only [h]
  have hlow3 : (1732:ℝ)/1000 < Real.sqrt 3 := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hl : (933:ℝ)/1000 < Real.cos (Real.pi/12)^2 := by linarith only [hcos_sq, hlow3]
  have hp : (7:ℝ)/10 < (Real.cos t ^ 5)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    have hh := pow_lt_pow_left₀ hl (by norm_num : 0≤(933:ℝ)/1000) (by decide : 5 ≠ 0)
    have hcc := pow_le_pow_left₀ hc0 hc (2*5)
    simp only [pow_mul] at hcc
    exact (show (7:ℝ)/10 < (933/1000)^5 by norm_num).trans (hh.trans_le hcc)
  have hu : Real.sqrt (1-(Real.cos t ^ 5)^2) ≤ (11:ℝ)/20 := by
    have hs := Real.sqrt_le_sqrt (show 1-(Real.cos t ^ 5)^2 ≤ ((11:ℝ)/20)^2 by
      nlinarith only [hp])
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ)≤11/20)] at hs
  rw [five_reference_trace_five]
  have hlow2 : (707:ℝ)/500 < Real.sqrt 2 := by
    apply (Real.lt_sqrt (by norm_num)).2; norm_num
  have hlow5 : (559:ℝ)/250 < Real.sqrt 5 := by
    apply (Real.lt_sqrt (by norm_num)).2; norm_num
  have hlow : (1:ℝ)/2 + 707/2000 + 559/5000 ≤ 1/2+Real.sqrt 2/4+Real.sqrt 5/20 :=
    by linarith only [hlow2, hlow5]
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2+707/2000+559/5000) hlow 2
  nlinarith only [hu, hsq]

theorem frozen_five_copies_five_of_separated
    (h : FiveSeparatedTraceBound 5 (Real.pi/12)) : FrozenFive 5 :=
  frozen_five_of_gap_bounds 5 (Real.pi/12) h five_copy_close_pair

end EB93
