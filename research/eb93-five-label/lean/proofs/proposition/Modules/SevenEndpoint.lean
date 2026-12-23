import SevenSupport
import SevenCosBound
import FiveLiteral

open Matrix BigOperators Set

namespace EB93

private theorem seven_gaps_ranges (g : Fin 5 → ℝ) (h : ∑ i,g i = Real.pi)
    (hg : ∀ i, (2/5:ℝ) ≤ g i) :
    (∀ i, g i ∈ Icc (2/5) sevenHigh) ∧
    (∀ i, g i + g (i+1) ∈ Icc (4/5) sevenPairHigh) := by
  let u : Fin 5 → ℝ := fun i => g i-2/5
  have hu (i : Fin 5) : 0 ≤ u i := sub_nonneg.mpr (hg i)
  have hsum : ∑ i, u i = Real.pi-5*(2/5) := by
    unfold u
    rw [Finset.sum_sub_distrib,h]
    norm_num [nsmul_eq_mul]
  constructor
  · intro i
    have hh := Finset.single_le_sum (s := Finset.univ) (f := u)
      (fun j _ => hu j) (Finset.mem_univ i)
    rw [hsum] at hh
    change g i-2/5 ≤ _ at hh
    exact ⟨hg i, by unfold sevenHigh; linarith only [hh]⟩
  · intro i
    have hii : i ≠ i+1 := by fin_cases i <;> decide
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (f := u) (s := {i,i+1}) (t := Finset.univ) (Finset.subset_univ _)
      (fun j _ _ => hu j)
    rw [Finset.sum_pair hii,hsum] at hh
    change g i-2/5+(g (i+1)-2/5) ≤ _ at hh
    exact ⟨by linarith only [hg i,hg (i+1)], by unfold sevenPairHigh; linarith only [hh]⟩

private theorem pair_range_pow (x : ℝ) (hx : x ∈ Icc (4/5) sevenPairHigh) :
    -(1/500 : ℝ) ≤ Real.cos x^7 ∧ Real.cos x^7 ≤ 1/10 := by
  have h0 : 0 ≤ x := (by norm_num : (0:ℝ)≤4/5).trans hx.1
  have hπ : x ≤ Real.pi := by
    have h := hx.2
    unfold sevenPairHigh at h
    linarith only [h]
  have hcosU : Real.cos x ≤ (7:ℝ)/10 := by
    apply (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hπ hx.1).trans
    exact (seven_cos_upper_taylor (by norm_num)).trans (by norm_num)
  constructor
  · by_cases hn : Real.pi/2 ≤ x
    · have hb : |x-Real.pi/2| ≤ (3:ℝ)/8 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hn)]
        have h := hx.2
        unfold sevenPairHigh at h
        linarith only [h,Real.pi_lt_d20]
      have hc := (Real.abs_cos_sub_cos_le x (Real.pi/2)).trans hb
      rw [Real.cos_pi_div_two,sub_zero] at hc
      have h := pow_le_pow_left₀ (abs_nonneg (Real.cos x)) hc 7
      rw [← abs_pow] at h
      linarith only [(abs_le.mp h).1]
    · have h := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by linarith only [Real.pi_pos,h0] : -(Real.pi/2) ≤ x) (le_of_not_ge hn)
      exact (by norm_num : -(1/500:ℝ) ≤ 0).trans (pow_nonneg h _)
  · by_cases h : 0 ≤ Real.cos x
    · exact (pow_le_pow_left₀ h hcosU 7).trans (by norm_num)
    · have hpow : Real.cos x^7 ≤ 0 := by
        rw [show (7:ℕ)=6+1 by decide,pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h)
      exact hpow.trans (by norm_num)

private theorem single_range_pow (x : ℝ) (hx : x ∈ Icc (2/5) sevenHigh) :
    0 ≤ Real.cos x^7 ∧ Real.cos x^7 ≤ 563/1000 := by
  have h0 : 0 ≤ x := (by norm_num : (0:ℝ)≤2/5).trans hx.1
  have hp := hx.2.trans seven_high_lt_half
  have hcos := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith only [Real.pi_pos,h0] : -(Real.pi/2) ≤ x) hp
  have hcosU : Real.cos x ≤ (9211:ℝ)/10000 := by
    apply (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
      (hp.trans (by linarith only [Real.pi_pos])) hx.1).trans
    exact (seven_cos_upper_taylor (by norm_num)).trans (by norm_num)
  exact ⟨pow_nonneg hcos _, (pow_le_pow_left₀ hcos hcosU 7).trans (by norm_num)⟩

private theorem mean_bounds (f : Fin 5 → ℝ) {a b : ℝ}
    (h : ∀ i, a ≤ f i ∧ f i ≤ b) : a ≤ (∑ i,f i)/5 ∧ (∑ i,f i)/5 ≤ b := by
  have h1 : (∑ _i : Fin 5, a) ≤ ∑ i, f i := Finset.sum_le_sum fun i _ => (h i).1
  have h2 : (∑ i, f i) ≤ ∑ _i : Fin 5, b := Finset.sum_le_sum fun i _ => (h i).2
  norm_num [nsmul_eq_mul] at h1 h2
  exact ⟨by linarith only [h1],by linarith only [h2]⟩

theorem seven_separated_trace : FiveSeparatedTraceBound 7 (2/5) := by
  intro g hg hsum
  have hge : ∀ i, (2/5:ℝ) ≤ g i := fun i => (hg i).le
  obtain ⟨hr,hs⟩ := seven_gaps_ranges g hsum hge
  have hm : ∑ i,g i = 5*sixMean := by rw [hsum]; unfold sixMean; ring
  obtain ⟨ha,hab⟩ := five_residual_comparison 7 g (m := sixMean) (A := 9/10) (B := 31/20)
    (r := 11/50) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i => seven_single_residual (hr i)) (fun i => seven_pair_residual (hs i))
  let a := gapMean 7 g
  let b := pairMean 7 g
  have hA : 0 ≤ a ∧ a ≤ 563/1000 := mean_bounds _ fun i => single_range_pow _ (hr i)
  have hB : -(1/500:ℝ) ≤ b ∧ b ≤ 1/10 := mean_bounds _ fun i => pair_range_pow _ (hs i)
  have hi : ∃ i, sixMean ≤ g i := by
    by_contra! hn
    have h := Finset.sum_lt_sum (s := Finset.univ) (f := g) (g := fun _ => sixMean)
      (fun i _ => (hn i).le) ⟨0,Finset.mem_univ _,hn 0⟩
    rw [hm] at h
    norm_num [nsmul_eq_mul] at h
  obtain ⟨i,hi⟩ := hi
  have ha_i : Real.cos (g i)^7 ≤ 227/1000 := by
    have hc0 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by have hh := (hr i).1; linarith only [hh,Real.pi_pos])
      ((hr i).2.trans seven_high_lt_half)
    have hc1 : Real.cos (g i) ≤ pentagonCos :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (((hr i).2.trans seven_high_lt_half).trans (by linarith only [Real.pi_pos])) hi
    exact (pow_le_pow_left₀ hc0 (hc1.trans sixCosBounds.2.1) 7).trans (by norm_num)
  have hsumA : ∑ j, Real.cos (g j)^7 ≤ (2479:ℝ)/1000 := by
    calc
      _ ≤ ∑ j : Fin 5, ((563:ℝ)/1000-if j=i then 336/1000 else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j=i
        · subst j; norm_num; exact ha_i
        · simpa [hj] using (single_range_pow _ (hr j)).2
      _ = _ := by simp [Finset.sum_sub_distrib,nsmul_eq_mul]; norm_num
  have hA' : a ≤ (2479:ℝ)/5000 := by
    change (∑ j, Real.cos (g j)^7)/5 ≤ _
    linarith only [hsumA]
  unfold fiveGapTrace
  rw [show fiveParity 7 = -1 by norm_num [fiveParity]]
  apply seven_trace_bound a b
  · change 0 ≤ 1-2*a+2*b
    linarith only [hA',hB.1]
  · change 0 ≤ 1-2*pentagonCosTwo*a-2*pentagonCos*b
    have hca := mul_le_mul sixCosBounds.2.2.2 hA' hA.1 (by norm_num)
    have hcb := mul_le_mul_of_nonneg_left hB.2
      (show 0 ≤ pentagonCos from (by norm_num : (0:ℝ)≤80901/100000).trans sixCosBounds.1)
    have hcb' := hcb.trans (mul_le_mul_of_nonneg_right sixCosBounds.2.1 (by norm_num : (0:ℝ)≤1/10))
    linarith only [hca,hcb']
  · change 0 ≤ 1+2*pentagonCos*a+2*pentagonCosTwo*b
    have hca := mul_nonneg (show 0 ≤ pentagonCos from (by norm_num : (0:ℝ)≤80901/100000).trans sixCosBounds.1) hA.1
    have hcb := mul_le_mul_of_nonneg_left hB.1
      (show 0 ≤ pentagonCosTwo from (by norm_num : (0:ℝ)≤30901/100000).trans sixCosBounds.2.2.1)
    have hcb' := (mul_le_mul_of_nonpos_right sixCosBounds.2.2.2 (by norm_num : -(1/500:ℝ)≤0)).trans hcb
    linarith only [hca,hcb']
  · exact ha
  · exact hab

theorem frozen_five_seven_copies : FrozenFive 7 :=
  frozen_five_of_gap_bounds 7 (2/5) seven_separated_trace seven_close_pair

end EB93
