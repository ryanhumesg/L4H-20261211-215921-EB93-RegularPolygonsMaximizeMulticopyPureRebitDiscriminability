import CopySpectrum
import SixAngularBounds

open Matrix BigOperators

namespace EB93

private theorem coefficient_bounds (odd : Bool) (i : Fin 3) :
    |copyC odd i| ≤ 1 ∧ |copyD i| ≤ 1 := by
  have h := sixCosBounds
  cases odd <;> fin_cases i <;> norm_num [copyC,copyD,abs_neg]
  all_goals exact ⟨abs_le.mpr ⟨by linarith only [h.1,h.2.2.1],by linarith only [h.2.1,h.2.2.2]⟩,
    abs_le.mpr ⟨by linarith only [h.1,h.2.2.1],by linarith only [h.2.1,h.2.2.2]⟩⟩

private theorem coefficient_weight (i : Fin 3) : 0 ≤ copyW i := by
  fin_cases i <;> norm_num [copyW]

private theorem coefficient_cancellations (odd : Bool) (a b : ℝ) :
    (∑ i, copyW i * copyC odd i) = 0 ∧ (∑ i, copyW i * copyD i) = 0 ∧
    (∑ i, copyW i * (copyC odd i * (2*copyC odd i*a+2*copyD i*b)/2)) = (5/2)*a ∧
    (∑ i, copyW i * (copyD i * (2*copyC odd i*a+2*copyD i*b)/2)) = (5/2)*b ∧
    (∑ i, copyW i * (2*copyC odd i*a+2*copyD i*b)^2) = 10*(a^2+b^2) := by
  cases odd <;> simp [Fin.sum_univ_succ,copyW,copyC,copyD]
  all_goals rw [pentagonCos_eq,pentagonCosTwo_eq]
  all_goals
    refine ⟨?_,?_,?_,?_,?_⟩ <;> ring_nf
    all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
    all_goals ring

theorem tail_power_bounds (k : ℕ) (hk : 14 ≤ k) :
    0 < pentagonCos^k ∧ pentagonCos^k ≤ 1/16 ∧
    0 ≤ pentagonCosTwo^k ∧ pentagonCosTwo^k ≤ pentagonCos^k/4 := by
  obtain ⟨hcL,hcU,hdL,hdU⟩ := sixCosBounds
  have hc : 0 < pentagonCos := by linarith only [hcL]
  have hd : 0 ≤ pentagonCosTwo := by linarith only [hdL]
  have h1 : pentagonCos ≤ 13/16 := by linarith only [hcU]
  have h2 : pentagonCosTwo ≤ (1/2)*pentagonCos := by linarith only [hdU,hcL]
  refine ⟨pow_pos hc _,?_,pow_nonneg hd _,?_⟩
  · exact (pow_le_pow_left₀ hc.le h1 k).trans
      ((pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤13/16) (by norm_num) hk).trans (by norm_num))
  · have hw := pow_le_pow_left₀ hd h2 k
    rw [mul_pow] at hw
    exact hw.trans ((mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) hk).trans
        (by norm_num : (1/2:ℝ)^14 ≤ 1/4)) (pow_nonneg hc.le _)).trans_eq (by ring))

private noncomputable def spectralDelta (odd : Bool) (a b : ℝ) (i : Fin 3) : ℝ :=
  2*copyC odd i*a+2*copyD i*b

private theorem delta_cap (odd : Bool) {a b : ℝ}
    (ha : 0 ≤ a) (haU : a ≤ 1/16) (hb : 0 ≤ b) (hbU : b ≤ a/4) (i : Fin 3) :
    |spectralDelta odd a b i| ≤ 5/32 := by
  obtain ⟨hC,hD⟩ := coefficient_bounds odd i
  unfold spectralDelta
  have h₁ := mul_le_of_le_one_left ha hC
  have h₂ := mul_le_of_le_one_left hb hD
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,
    abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  nlinarith only [h₁,h₂,haU,hbU]

private theorem rational_sqrt_remainders {t : ℝ} (ht : |t| ≤ 5/32) :
    0 < 1+t ∧
    0 ≤ 1/Real.sqrt (1+t)-1+t/2 ∧ 1/Real.sqrt (1+t)-1+t/2 ≤ t^2 ∧
    0 ≤ 1-Real.sqrt (1+t)+t/2 ∧
    1-Real.sqrt (1+t)+t/2 ≤ t^2/(2*(19/10)^2) := by
  let s := Real.sqrt (1+t)
  have ht' := abs_le.mp ht
  have h : 0 < 1+t := by linarith only [ht'.1]
  have hs : 0 < s := Real.sqrt_pos.mpr h
  have hsq : s^2 = 1+t := Real.sq_sqrt h.le
  have hL : (9:ℝ)/10 ≤ s :=
    (Real.le_sqrt (by norm_num) h.le).2 (by linarith only [ht'.1])
  have hprod : 0 ≤ s-9/10 := sub_nonneg.mpr hL
  have hl : (s+2) ≤ 2*s*(s+1)^2 := by
    nlinarith only [hL,mul_nonneg hprod (sq_nonneg (s+1)),
      sq_nonneg (s-9/10)]
  have hD : 0 < 2*s := by positivity
  have hD' : 0 < 2*(s+1)^2 := by positivity
  have he : 1/s-1+t/2 = (s-1)^2*(s+2)/(2*s) := by
    apply (eq_div_iff hD.ne').2
    field_simp [hs.ne']
    linear_combination -s * hsq
  have hsT : (s-1)^2*(s+1)^2=t^2 := by
    rw [← mul_pow,show (s-1)*(s+1)=t by linarith only [hsq,show (s-1)*(s+1)=s^2-1 by ring]]
  have hR : 1-s+t/2 = t^2/(2*(s+1)^2) := by
    rw [← hsT]
    apply (eq_div_iff hD'.ne').2
    linear_combination (s+1)^2 * (-hsq)
  change 0 < 1+t ∧ 0 ≤ 1/s-1+t/2 ∧ 1/s-1+t/2 ≤ t^2 ∧
    0 ≤ 1-s+t/2 ∧ 1-s+t/2 ≤ t^2/(2*(19/10)^2)
  refine ⟨h,by rw [he]; positivity,?_,by rw [hR]; positivity,?_⟩
  · rw [he,div_le_iff₀ hD,← hsT]
    nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (s-1))]
  · rw [hR]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤19/10)
      (show (19:ℝ)/10 ≤ s+1 by linarith only [hL]) 2) (by norm_num)

end EB93
