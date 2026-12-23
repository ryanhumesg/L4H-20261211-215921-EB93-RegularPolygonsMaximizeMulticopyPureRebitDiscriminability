import SixSingle
import SixSupport
import FiveLiteral

open Matrix BigOperators Set

namespace EB93

private theorem six_gaps_ranges (g : Fin 5 → ℝ) (h : ∑ i,g i = Real.pi)
    (hg : ∀ i, (39/100:ℝ) ≤ g i) :
    (∀ i, g i ∈ Icc (39/100) sixHigh) ∧
    (∀ i, g i + g (i+1) ∈ Icc (39/100) (Real.pi-39/100)) := by
  let u : Fin 5 → ℝ := fun i => g i-39/100
  have hu (i : Fin 5) : 0 ≤ u i := sub_nonneg.mpr (hg i)
  have hsum : ∑ i, u i = Real.pi-5*(39/100) := by
    unfold u
    rw [Finset.sum_sub_distrib,h]
    norm_num [nsmul_eq_mul]
  constructor
  · intro i
    have hh := Finset.single_le_sum (s := Finset.univ) (f := u)
      (fun j _ => hu j) (Finset.mem_univ i)
    rw [hsum] at hh
    change g i-39/100 ≤ _ at hh
    exact ⟨hg i, by unfold sixHigh; linarith only [hh]⟩
  · intro i
    have hii : i ≠ i+1 := by fin_cases i <;> decide
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (f := u) (s := {i,i+1}) (t := Finset.univ) (Finset.subset_univ _)
      (fun j _ _ => hu j)
    rw [Finset.sum_pair hii,hsum] at hh
    change g i-39/100+(g (i+1)-39/100) ≤ _ at hh
    exact ⟨by linarith only [hg i,hg (i+1)], by linarith only [hh]⟩

private theorem cos_abs_on_reflected_interval {y x : ℝ} (hy : 0 ≤ y) (hx : x ∈ Icc y (Real.pi-y)) :
    |Real.cos x| ≤ Real.cos y := by
  have hxP : x ≤ Real.pi := by linarith only [hx.2,hy]
  have h₁ := Real.cos_le_cos_of_nonneg_of_le_pi hy hxP hx.1
  have h₂ := Real.cos_le_cos_of_nonneg_of_le_pi (hy.trans hx.1)
    (by linarith only [hy] : Real.pi-y ≤ Real.pi) hx.2
  rw [Real.cos_pi_sub] at h₂
  exact abs_le.mpr ⟨h₂,h₁⟩

private theorem coarse_cos_pow {x : ℝ} (hx : x ∈ Icc (39/100) (Real.pi-39/100)) :
    0 ≤ Real.cos x^6 ∧ Real.cos x^6 ≤ 65/100 := by
  have hc := cos_abs_on_reflected_interval (by norm_num) hx
  have h : Real.cos (39/100) ≤ (93:ℝ)/100 := by
    have hh := (abs_le.mp (Real.cos_bound (show |(39/100:ℝ)| ≤ 1 by norm_num))).2
    norm_num at hh
    linarith only [hh]
  have hp := pow_le_pow_left₀ (abs_nonneg _) (hc.trans h) 6
  rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ Real.cos x^6)] at hp
  exact ⟨by positivity,hp.trans (by norm_num)⟩

private theorem six_scalar_means (g : Fin 5 → ℝ) (h : ∑ i,g i = Real.pi)
    (hg : ∀ i, (39/100:ℝ) ≤ g i) :
    (0 ≤ gapMean 6 g ∧ gapMean 6 g ≤ 58/100) ∧
    (0 ≤ pairMean 6 g ∧ pairMean 6 g ≤ 65/100) := by
  obtain ⟨h₁,h₂⟩ := six_gaps_ranges g h hg
  have hi : ∃ i, sixMean ≤ g i := by
    by_contra! hn
    have hh := Finset.sum_lt_sum (s := Finset.univ) (f := g) (g := fun _ => sixMean)
      (fun i _ => (hn i).le) ⟨0, Finset.mem_univ _,hn 0⟩
    rw [h] at hh
    simp [nsmul_eq_mul,sixMean] at hh
    linarith only [hh]
  obtain ⟨i,hi⟩ := hi
  have hpi : Real.cos (g i)^6 ≤ 29/100 := by
    have hx : g i ∈ Icc sixMean (Real.pi-sixMean) := by
      refine ⟨hi,?_⟩
      have hh := (h₁ i).2
      unfold sixHigh at hh
      unfold sixMean
      linarith only [hh,Real.pi_lt_d20]
    have hc := cos_abs_on_reflected_interval (show 0 ≤ sixMean by unfold sixMean; positivity) hx
    have hcp := pow_le_pow_left₀ (abs_nonneg _) (hc.trans sixCosBounds.2.1) 6
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ Real.cos (g i)^6)] at hcp
    exact hcp.trans (by norm_num)
  have hother (j : Fin 5) : 0 ≤ Real.cos (g j)^6 ∧ Real.cos (g j)^6 ≤ 65/100 := by
    apply coarse_cos_pow
    have hh := (h₁ j).2
    exact ⟨hg j, by unfold sixHigh at hh; linarith only [hh]⟩
  have hsum1 : ∑ j, Real.cos (g j)^6 ≤ (289:ℝ)/100 := by
    calc
      _ ≤ ∑ j : Fin 5, ((65:ℝ)/100 - if j=i then 36/100 else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j=i
        · subst j; norm_num; exact hpi
        · simpa [hj] using (hother j).2
      _ = _ := by simp [Finset.sum_sub_distrib,nsmul_eq_mul]; norm_num
  have hsum2 : ∑ j, Real.cos (g j+g (j+1))^6 ≤ 5*((65:ℝ)/100) := by
    calc
      _ ≤ ∑ _j : Fin 5, (65:ℝ)/100 :=
        Finset.sum_le_sum fun j _ => (coarse_cos_pow (h₂ j)).2
      _ = _ := by simp [nsmul_eq_mul]
  unfold gapMean pairMean fiveGapPowers fivePairPowers
  refine ⟨⟨div_nonneg (Finset.sum_nonneg fun j _ => (hother j).1) (by norm_num),?_⟩,
    ⟨div_nonneg (Finset.sum_nonneg fun j _ => (coarse_cos_pow (h₂ j)).1) (by norm_num),?_⟩⟩
  · linarith only [hsum1]
  · linarith only [hsum2]

theorem six_separated_trace : FiveSeparatedTraceBound 6 (39/100) := by
  intro g hg hsum
  have hge : ∀ i, (39/100:ℝ) ≤ g i := fun i => (hg i).le
  obtain ⟨hr,_⟩ := six_gaps_ranges g hsum hge
  obtain ⟨ha,hab⟩ := six_comparison_of_single_residual g hsum (fun i => six_single_residual (hr i))
  obtain ⟨hA,hB⟩ := six_scalar_means g hsum hge
  let a := gapMean 6 g
  let b := pairMean 6 g
  have ha0 : (27:ℝ)/100 ≤ a := by
    have hc : (0:ℝ) ≤ 80901/100000 := by norm_num
    have h := (pow_le_pow_left₀ hc sixCosBounds.1 6).trans ha
    exact (by norm_num : (27:ℝ)/100 ≤ (80901/100000)^6).trans h
  obtain ⟨hcL,hcU,hdL,hdU⟩ := sixCosBounds
  have hc : 0 ≤ pentagonCos := by linarith only [hcL]
  have hd : 0 ≤ pentagonCosTwo := by linarith only [hdL]
  unfold fiveGapTrace
  rw [show fiveParity 6 = 1 by norm_num [fiveParity]]
  apply six_trace_bound a b
  · change 0 ≤ 1+2*a+2*b
    linarith only [hA.1,hB.1]
  · change 0 ≤ 1+2*pentagonCosTwo*a-2*pentagonCos*b
    have hda := mul_le_mul hdL ha0 (by norm_num) hd
    have hcb := mul_le_mul hcU hB.2 hB.1 (by norm_num)
    linarith only [hda,hcb]
  · change 0 ≤ 1-2*pentagonCos*a+2*pentagonCosTwo*b
    have hca := mul_le_mul hcU hA.2 hA.1 (by norm_num)
    have hdb := mul_nonneg hd hB.1
    linarith only [hca,hdb]
  · exact ha
  · exact hab

theorem frozen_five_six_copies : FrozenFive 6 :=
  frozen_five_of_gap_bounds 6 (39/100) six_separated_trace six_close_pair

end EB93
