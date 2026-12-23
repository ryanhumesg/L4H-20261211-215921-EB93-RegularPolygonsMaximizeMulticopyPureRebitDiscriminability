import TailScalar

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

theorem sqrtRemainders {t : ℝ} (ht : |t| ≤ 5/32) :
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

theorem tail_spectral_data (odd : Bool) {a b : ℝ}
    (ha : 0 < a) (haU : a ≤ 1/16) (hb : 0 ≤ b) (hbU : b ≤ a/4) :
    (∀ i, 0 < copyEig odd a b i) ∧
    copySlopeA odd a b < 0 ∧ copySlopeA odd a b+2*copySlopeB odd a b < 0 ∧
    1-(fiveTraceRoot (copySign odd) a b/5)^2 ≤ (3/5)*a^2 := by
  let t := spectralDelta odd a b
  have h (i : Fin 3) := sqrtRemainders (delta_cap odd ha.le haU hb hbU i)
  have he (i : Fin 3) : 0 < copyEig odd a b i := by
    simpa only [copyEig,spectralDelta,add_assoc] using (h i).1
  obtain ⟨hC,hD,hAC,hBD,hT⟩ := coefficient_cancellations odd a b
  change (∑ i, copyW i * (copyC odd i * t i / 2)) = _ at hAC
  change (∑ i, copyW i * (copyD i * t i / 2)) = _ at hBD
  change (∑ i,copyW i * (t i)^2) = _ at hT
  have hErr (c : Fin 3 → ℝ) (hcap : ∀ i, |c i| ≤ 1) :
      (∑ i, copyW i * (c i * (1/Real.sqrt (1+t i)-1+t i/2))) ≤ 10*(a^2+b^2) := by
    rw [← hT]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (coefficient_weight i)
    exact (mul_le_of_le_one_left (h i).2.1 ((le_abs_self _).trans (hcap i))).trans (h i).2.2.1
  have hlin (c : Fin 3 → ℝ) :
      (∑ i, copyW i * (c i * (1/Real.sqrt (1+t i)-1+t i/2))) =
      (∑ i, copyW i * (c i / Real.sqrt (copyEig odd a b i))) -
      (∑ i, copyW i * c i) + (∑ i, copyW i * (c i*t i/2)) := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show copyEig odd a b i = 1+t i by simp only [copyEig,t,spectralDelta,add_assoc]]
    change copyW i * (c i * (1/Real.sqrt (1+t i)-1+t i/2)) =
      copyW i * (c i / Real.sqrt (1+t i)) - copyW i * c i + copyW i * (c i*t i/2)
    ring
  have hA := hErr (copyC odd) (fun i => (coefficient_bounds odd i).1)
  have hB := hErr copyD (fun i => (coefficient_bounds odd i).2)
  rw [hlin,hC,hAC] at hA
  rw [hlin,hD,hBD] at hB
  change copySlopeA odd a b - 0 + 5/2*a ≤ _ at hA
  change copySlopeB odd a b - 0 + 5/2*b ≤ _ at hB
  have hb₂ := pow_le_pow_left₀ hb hbU 2
  have ha₂ := mul_le_mul_of_nonneg_right haU ha.le
  have ha' := mul_pos (by norm_num : (0:ℝ)< (5/2)-(510/16)*(1/16)) ha
  refine ⟨he,by nlinarith only [hA,hb₂,ha₂,ha',hb],by nlinarith only [hA,hB,hb₂,ha₂,ha',hb],?_⟩
  have hwt : (∑ i, copyW i * t i) = 0 := by
    calc
      _ = 2*a*(∑ i, copyW i * copyC odd i)+2*b*(∑ i, copyW i * copyD i) := by
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by dsimp [t,spectralDelta]; ring
      _ = _ := by rw [hC,hD]; ring
  have hw : (∑ i,copyW i) = 5 := by norm_num [Fin.sum_univ_succ,copyW]
  have htrace := copy_trace odd a b (fun i => (he i).le)
  let T := fiveTraceRoot (copySign odd) a b
  have hR : (∑ i,copyW i*(1-Real.sqrt (1+t i)+t i/2)) = 5-T := by
    calc
      _ = (∑ i,copyW i) - (∑ i,copyW i*Real.sqrt (copyEig odd a b i)) +
        (∑ i,copyW i*t i)/2 := by
          rw [Finset.sum_div,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by
            rw [show copyEig odd a b i = 1+t i by simp only [copyEig,t,spectralDelta,add_assoc]]
            change copyW i*(1-Real.sqrt (1+t i)+t i/2) =
              copyW i-copyW i*Real.sqrt (1+t i)+copyW i*t i/2
            ring
      _ = _ := by rw [hw,← htrace,hwt]; rw [zero_div,add_zero]
  have hRL : 0 ≤ 5-T := by
    rw [← hR]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (coefficient_weight i) (h i).2.2.2.1
  have hRU : 5-T ≤ 10*(a^2+b^2)/(2*(19/10)^2) := by
    rw [← hR,← hT,Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h i).2.2.2.2 (coefficient_weight i)
  have hprod := mul_nonneg hRL hRL
  change 1-(T/5)^2 ≤ _
  have hscale : 5-T ≤ (500:ℝ)/361*(a^2+b^2) := by
    convert hRU using 1
    ring
  nlinarith only [hscale,hprod,hb₂,sq_nonneg a]

theorem tail_close_pair (k : ℕ) (hk : 14 ≤ k) : FiveClosePairBound k (Real.pi/6) := by
  obtain ⟨ha,haU,hb,hbU⟩ := tail_power_bounds k hk
  have hR := (tail_spectral_data (k % 2 = 1) ha haU hb hbU).2.2.2
  rw [← copy_parity] at hR
  change 1-(fiveReferenceTrace k/5)^2 ≤ _ at hR
  have hc : pentagonCos^2 ≤ (21:ℝ)/32 := by
    rw [pentagonCos_eq]
    have hs : Real.sqrt 5 ≤ (9:ℝ)/4 := Real.sqrt_le_iff.2 ⟨by norm_num,by norm_num⟩
    nlinarith only [hs,Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  have ha₂ : (pentagonCos^k)^2 ≤ (21/32:ℝ)^k := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hc k
  have h6 : (6:ℝ) ≤ ((8:ℝ)/7)^k :=
    (by norm_num : (6:ℝ) ≤ (8/7:ℝ)^14).trans (pow_le_pow_right₀ (by norm_num) hk)
  have hratio := mul_le_mul_of_nonneg_right h6 (pow_nonneg (by norm_num : (0:ℝ)≤21/32) k)
  rw [← mul_pow,show (8/7:ℝ)*(21/32)=3/4 by norm_num] at hratio
  have hcal : (6:ℝ)*(pentagonCos^k)^2 ≤ (3/4)^k :=
    (mul_le_mul_of_nonneg_left ha₂ (by norm_num)).trans hratio
  intro x hx hxl
  have hxπ : Real.pi/6 ≤ Real.pi := by linarith only [Real.pi_pos]
  have hx₀ : 0 ≤ Real.cos (Real.pi/6) := by rw [Real.cos_pi_div_six]; positivity
  have hC := Real.cos_le_cos_of_nonneg_of_le_pi hx hxπ hxl
  have hP := pow_le_pow_left₀ (pow_nonneg hx₀ k) (pow_le_pow_left₀ hx₀ hC k) 2
  rw [← pow_mul,Nat.mul_comm k 2,pow_mul,Real.sq_cos_pi_div_six] at hP
  have h₁ : 0 ≤ Real.cos x := hx₀.trans hC
  have h₂ : 0 ≤ 1-(Real.cos x^k)^2 := by
    have h : (Real.cos x^k)^2 ≤ 1 := pow_le_one₀ (pow_nonneg h₁ k) (pow_le_one₀ h₁ (Real.cos_le_one _))
    linarith only [h]
  have hs := Real.sq_sqrt h₂
  nlinarith only [hs,hP,hcal,hR,sq_nonneg (Real.sqrt (1-(Real.cos x^k)^2)-1)]

end EB93
