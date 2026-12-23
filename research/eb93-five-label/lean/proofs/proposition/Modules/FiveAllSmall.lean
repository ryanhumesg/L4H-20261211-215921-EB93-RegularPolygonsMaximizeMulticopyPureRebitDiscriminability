import FiveFourSharp

open Matrix BigOperators

namespace EB93

private theorem even_roots_four :
    let c := pentagonCos
    let d := pentagonCosTwo
    1+2*c^4+2*d^4=15/8 ∧
      1+2*d*c^4-2*c*d^4=5/4 ∧ 1-2*c*c^4+2*d*d^4=5/16 := by
  dsimp only
  rw [pentagonCos_eq, pentagonCosTwo_eq]
  let s := Real.sqrt 5
  have h2 : s^2=5 := Real.sq_sqrt (by norm_num)
  have h4 : s^4=25 := by
    calc
      _ = (s^2)^2 := by ring
      _ = _ := by rw [h2]; norm_num
  refine ⟨?_, ?_, ?_⟩ <;> ring_nf <;> try rw [h2]; try rw [h4]; ring

theorem five_reference_score_four :
    (fiveReferenceTrace 4 / 5)^2 = ((Real.sqrt 6/4+3/2)^2)/5 := by
  have he := even_roots_four
  dsimp only at he
  unfold fiveReferenceTrace
  rw [show fiveParity 4 = 1 by norm_num [fiveParity]]
  simp only [← pentagonCos.eq_def, ← pentagonCosTwo.eq_def]
  rw [five_even_sqrt_trace _ _ (by rw [he.1]; norm_num) (by rw [he.2.1]; norm_num)
    (by rw [he.2.2]; norm_num), he.1, he.2.1, he.2.2]
  have h0 : Real.sqrt (15/8) = Real.sqrt 5 * (Real.sqrt 6/4) := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤5),
      Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
    norm_num
  have h1 : Real.sqrt (5/4) = Real.sqrt 5/2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
    norm_num
  have h2 : Real.sqrt (5/16) = Real.sqrt 5/4 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
    norm_num
  rw [h0,h1,h2]
  have hcorrect : ((Real.sqrt 5*(Real.sqrt 6/4)+2*(Real.sqrt 5/2)+2*(Real.sqrt 5/4))/5)^2 =
      ((Real.sqrt 6/4+3/2)^2)/5 := by
    rw [show Real.sqrt 5*(Real.sqrt 6/4)+2*(Real.sqrt 5/2)+2*(Real.sqrt 5/4) =
       Real.sqrt 5*(Real.sqrt 6/4+3/2) by ring, div_pow, mul_pow,
       Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
    ring
  exact hcorrect

theorem frozen_five_four_copies : FrozenFive 4 := by
  obtain ⟨M,hM,hscore⟩ := five_square_root_attains 4
  change frozenSuccess 4 polygonFive M = (fiveReferenceTrace 4/5)^2 at hscore
  rw [five_reference_score_four] at hscore
  exact ⟨M,hM,fun v hv E hE => hscore ▸ five_fourth_copy_sharp_upper v hv E hE⟩

theorem frozen_five_up_to_four (k : ℕ) (hk : 0 < k) (hk' : k ≤ 4) : FrozenFive k := by
  by_cases h : k ≤ 3
  · exact frozen_five_up_to_three k hk h
  · have he : k = 4 := by omega
    exact he ▸ frozen_five_four_copies

end EB93
