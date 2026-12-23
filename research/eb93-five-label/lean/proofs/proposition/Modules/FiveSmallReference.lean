import FiveReference

open Matrix BigOperators

namespace EB93
private theorem sqRoot5pow :
    let s := Real.sqrt 5
    s^2=5 ∧ s^3=5*s ∧ s^4=25 := by
  let s := Real.sqrt 5
  have hs : s^2=5 := Real.sq_sqrt (by norm_num)
  refine ⟨hs, ?_, ?_⟩
  · change s^3=5*s
    rw [pow_succ, hs]
  · change s^4=25
    calc
      _ = (s^2)^2 := by ring
      _ = _ := by rw [hs]; norm_num

private theorem even_roots_two :
    let c := pentagonCos
    let d := pentagonCosTwo
    1+2*c^2+2*d^2=5/2 ∧ 1+2*d*c^2-2*c*d^2=5/4 ∧ 1-2*c*c^2+2*d*d^2=0 := by
  dsimp only
  rw [pentagonCos_eq, pentagonCosTwo_eq]
  obtain ⟨h2,_,_⟩ := sqRoot5pow
  refine ⟨?_, ?_, ?_⟩ <;> ring_nf <;> simp only [h2] <;> ring

theorem five_reference_score_two :
    (fiveReferenceTrace 2 / 5)^2 = ((Real.sqrt 2/2+1)^2)/5 := by
  have he := even_roots_two
  dsimp only at he
  unfold fiveReferenceTrace
  rw [show fiveParity 2 = 1 by norm_num [fiveParity]]
  simp only [← pentagonCos.eq_def, ← pentagonCosTwo.eq_def]
  rw [five_even_sqrt_trace _ _ (by rw [he.1]; norm_num) (by rw [he.2.1]; norm_num)
    (by rw [he.2.2]), he.1, he.2.1, he.2.2]
  have h1 : Real.sqrt (5/2) = Real.sqrt 5 * (Real.sqrt 2/2) := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤5),
      Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  have h2 : Real.sqrt (5/4) = Real.sqrt 5/2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
    norm_num
  rw [h1,h2,Real.sqrt_zero,mul_zero,add_zero]
  rw [show Real.sqrt 5 * (Real.sqrt 2/2) + 2*(Real.sqrt 5/2) =
    Real.sqrt 5*(Real.sqrt 2/2+1) by ring,div_pow,mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  ring

private theorem odd_roots_three :
    let c := pentagonCos
    let d := pentagonCosTwo
    1-2*c^3+2*d^3=0 ∧ 1-2*d*c^3-2*c*d^3=5/8 ∧ 1+2*c*c^3+2*d*d^3=15/8 := by
  dsimp only
  rw [pentagonCos_eq, pentagonCosTwo_eq]
  obtain ⟨h2,_,h4⟩ := sqRoot5pow
  refine ⟨?_, ?_, ?_⟩ <;> ring_nf <;> simp only [h2,h4] <;> ring

theorem five_reference_score_three :
    (fiveReferenceTrace 3 / 5)^2 = ((Real.sqrt 2/2+Real.sqrt 6/2)^2)/5 := by
  have he := odd_roots_three
  dsimp only at he
  unfold fiveReferenceTrace
  rw [show fiveParity 3 = -1 by norm_num [fiveParity]]
  simp only [← pentagonCos.eq_def, ← pentagonCosTwo.eq_def]
  rw [five_odd_sqrt_trace _ _ (by rw [he.1]) (by rw [he.2.1]; norm_num)
    (by rw [he.2.2]; norm_num), he.1, he.2.1, he.2.2]
  have h1 : Real.sqrt (5/8) = Real.sqrt 5 * Real.sqrt 2/4 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤5),
      Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  have h2 : Real.sqrt (15/8) = Real.sqrt 5 * Real.sqrt 6/4 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤5),
      Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
    norm_num
  rw [h1,h2,Real.sqrt_zero,zero_add]
  rw [show 2*(Real.sqrt 5*Real.sqrt 2/4)+2*(Real.sqrt 5*Real.sqrt 6/4) =
    Real.sqrt 5*(Real.sqrt 2/2+Real.sqrt 6/2) by ring,div_pow,mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  ring

end EB93
