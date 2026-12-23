import MiddleSupport

open Matrix BigOperators Set

namespace EB93

theorem five_gaps_ranges (g : Fin 5 → ℝ) (h : ∑ i,g i = Real.pi) (l : ℝ)
    (hg : ∀ i, l ≤ g i) :
    (∀ i, g i ∈ Icc l (Real.pi-4*l)) ∧
    (∀ i, g i + g (i+1) ∈ Icc (2*l) (Real.pi-3*l)) := by
  let u : Fin 5 → ℝ := fun i => g i-l
  have hu (i : Fin 5) : 0 ≤ u i := sub_nonneg.mpr (hg i)
  have hsum : ∑ i, u i = Real.pi-5*l := by
    unfold u
    rw [Finset.sum_sub_distrib,h]
    norm_num [nsmul_eq_mul]
  constructor
  · intro i
    have hh := Finset.single_le_sum (s := Finset.univ) (f := u)
      (fun j _ => hu j) (Finset.mem_univ i)
    rw [hsum] at hh
    change g i-l ≤ _ at hh
    exact ⟨hg i,by linarith only [hh]⟩
  · intro i
    have hii : i ≠ i+1 := by fin_cases i <;> decide
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (f := u) (s := {i,i+1}) (t := Finset.univ) (Finset.subset_univ _)
      (fun j _ _ => hu j)
    rw [Finset.sum_pair hii,hsum] at hh
    change g i-l+(g (i+1)-l) ≤ _ at hh
    exact ⟨by linarith only [hg i,hg (i+1)],by linarith only [hh]⟩

theorem middle_separated_trace (k : ℕ) (hk : 8 ≤ k) (hK : k ≤ 13) :
    FiveSeparatedTraceBound k (middleCut k) := by
  intro g hg hsum
  obtain ⟨hr,hs⟩ := five_gaps_ranges g hsum (middleCut k) (fun i => (hg i).le)
  have hm : ∑ i,g i = 5*sixMean := by rw [hsum]; unfold sixMean; ring
  obtain ⟨ha,hab⟩ := five_residual_comparison k g (m := sixMean) (A := 9/10) (B := 11/10)
    (r := 1/4) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i => middle_single_residual k hk hK (hr i))
    (fun i => middle_pair_residual k hk hK (hs i))
  obtain ⟨hpos,hA,hB,hAB,_⟩ := middle_support k hk hK
  have hG := five_mean_gram_psd k g hsum
  rw [copy_parity] at hG
  have he := copy_eig_nonneg _ _ _ hG
  have ht := copy_trace_tangent _ _ _ _ _ he hpos
  change pentagonCos^k ≤ gapMean k g at ha
  change (1/4)*(pairMean k g-pentagonCosTwo^k) ≤ gapMean k g-pentagonCos^k at hab
  apply sub_nonpos.mp
  change fiveTraceRoot (fiveParity k) (gapMean k g) (pairMean k g) -
    fiveTraceRoot (fiveParity k) (pentagonCos^k) (pentagonCosTwo^k) ≤ 0
  rw [copy_parity]
  apply ht.trans
  by_cases hb : pairMean k g ≤ pentagonCosTwo^k
  · exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hA.le (sub_nonneg.mpr ha))
      (mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr hb))
  · have h₁ := mul_le_mul_of_nonpos_left hab hA.le
    have h₂ := mul_nonpos_of_nonpos_of_nonneg hAB.le (sub_nonneg.mpr (le_of_not_ge hb))
    linarith only [h₁,h₂]

theorem frozen_five_middle_copies (k : ℕ) (hk : 8 ≤ k) (hK : k ≤ 13) : FrozenFive k :=
  frozen_five_of_gap_bounds k (middleCut k) (middle_separated_trace k hk hK)
    (middle_support k hk hK).2.2.2.2

end EB93
