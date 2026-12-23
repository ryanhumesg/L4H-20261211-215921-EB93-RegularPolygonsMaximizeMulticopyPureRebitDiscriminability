import FiveSigned
import FiveResidual
import FiveGlobalSupport
import FiveGramPSD
import FiveCutoff

open Set Matrix BigOperators

namespace EB93

private theorem five_gaps_ranges (g : Fin 5 → ℝ) (h : ∑ i,g i = Real.pi)
    (hg : ∀ i, (1/3:ℝ) ≤ g i) :
    (∀ i, g i ∈ Icc (1/3) fiveSingleHigh) ∧
    (∀ i, g i + g (i+1) ∈ Icc (2/3) fivePairHigh) := by
  let u : Fin 5 → ℝ := fun i => g i-1/3
  have hu (i : Fin 5) : 0 ≤ u i := sub_nonneg.mpr (hg i)
  have hsum : ∑ i, u i = Real.pi-5*(1/3) := by
    unfold u
    rw [Finset.sum_sub_distrib,h]
    norm_num [nsmul_eq_mul]
  constructor
  · intro i
    have hh := Finset.single_le_sum (s := Finset.univ) (f := u)
      (fun j _ => hu j) (Finset.mem_univ i)
    rw [hsum] at hh
    change g i-1/3 ≤ _ at hh
    exact ⟨hg i, by unfold fiveSingleHigh; linarith only [hh]⟩
  · intro i
    have hii : i ≠ i+1 := by fin_cases i <;> decide
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (f := u) (s := {i,i+1}) (t := Finset.univ) (Finset.subset_univ _)
      (fun j _ _ => hu j)
    rw [Finset.sum_pair hii,hsum] at hh
    change g i-1/3+(g (i+1)-1/3) ≤ _ at hh
    exact ⟨by linarith only [hg i,hg (i+1)], by unfold fivePairHigh; linarith only [hh]⟩

theorem five_signed_gap_means (g : Fin 5 → ℝ) (hg : ∀ i, (1/3:ℝ) ≤ g i)
    (hsum : ∑ i,g i = Real.pi) :
    angularPower 5 sixMean ≤ gapMean 5 g ∧
    (2/5)*(pairMean 5 g-angularPower 5 (2*sixMean)) ≤ gapMean 5 g-angularPower 5 sixMean := by
  obtain ⟨hg₁,hg₂⟩ := five_gaps_ranges g hsum hg
  have hm : ∑ i,g i = 5*sixMean := by rw [hsum]; unfold sixMean; ring
  let u : Fin 5 → ℝ := fun i => g i-sixMean
  have hu : ∑ i,u i = 0 := by simp [u,Finset.sum_sub_distrib,hm,nsmul_eq_mul]
  have hSingle (i : Fin 5) :
      signedSquare 50 100 (u i) ≤ 125*angularResidual 5 (g i) sixMean := by
    by_cases h : g i ≤ sixMean
    · have h0 : u i ≤ 0 := sub_nonpos.mpr h
      rw [signedSquare, ite_eq_left h0]
      change 50*(g i-sixMean)^2 ≤ _
      linarith only [five_single_left ⟨(hg₁ i).1,h⟩]
    · have h0 : ¬ u i ≤ 0 := fun h' => h (sub_nonpos.mp h')
      rw [signedSquare, ite_eq_right h0]
      change 100*(g i-sixMean)^2 ≤ _
      linarith only [five_single_right ⟨le_of_not_ge h,(hg₁ i).2⟩]
  have hPair (i : Fin 5) : 50*angularResidual 5 (g i+g (i+1)) (2*sixMean) ≤
      signedSquare 39 13 (u i+u (i+1)) := by
    rw [show u i+u (i+1) = g i+g (i+1)-2*sixMean by dsimp [u]; ring]
    by_cases h : g i+g (i+1) ≤ 2*sixMean
    · rw [signedSquare, ite_eq_left (sub_nonpos.mpr h)]
      linarith only [five_pair_left ⟨(hg₂ i).1,h⟩]
    · rw [signedSquare, ite_eq_right (fun h' => h (sub_nonpos.mp h'))]
      linarith only [five_pair_right ⟨le_of_not_ge h,(hg₂ i).2⟩]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hSingle i)
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hPair i)
  rw [← Finset.mul_sum, five_residual_sum 5 g hm] at hs
  rw [← Finset.mul_sum, five_pair_residual_sum 5 g hm] at hp
  have hq := five_signed_quadratic u hu
  unfold fiveSignedQ at hq
  have hn : 0 ≤ ∑ i, signedSquare 50 100 (u i) := by
    apply Finset.sum_nonneg
    intro i _
    unfold signedSquare
    split <;> positivity
  exact ⟨by linarith only [hs,hn],by linarith only [hs,hp,hq]⟩

theorem five_separated_trace_third : FiveSeparatedTraceBound 5 (1/3) := by
  intro g hg hsum
  obtain ⟨ha,hab⟩ := five_signed_gap_means g (fun i => (hg i).le) hsum
  have hp : fiveParity 5 = -1 := by norm_num [fiveParity]
  have hG := five_mean_gram_psd 5 g hsum
  rw [hp] at hG
  obtain ⟨h0,h1,h2⟩ := five_odd_gram_eigenvalues_nonneg _ _ hG
  unfold fiveGapTrace
  rw [hp]
  exact five_trace_le_of_signed_gap_means ha hab h2 h1 h0

theorem frozen_five_five_copies : FrozenFive 5 :=
  five_cutoff_residual_consumer five_separated_trace_third

/-- This is the literal frozen target specialized to five labels and five copies. -/
theorem literal_five_five_copies :
    let B := Fin 5 → Fin 2
    let poly : Fin 5 → Fin 2 → ℝ := fun i j =>
      let angle := Real.pi * (i.val : ℝ) / (5 : ℝ)
      if j.val = 0 then Real.cos angle else Real.sin angle
    let tv (v : Fin 2 → ℝ) (a : B) : ℝ := ∏ t : Fin 5, v (a t)
    let povm (E : Fin 5 → Matrix B B ℝ) : Prop :=
      (∀ i a b, E i a b = E i b a) ∧
      (∀ i (x : B → ℝ), 0 ≤ ∑ a, ∑ b, x a * E i a b * x b) ∧
      ∀ a b, ∑ i, E i a b = if a = b then 1 else 0
    let score (v : Fin 5 → Fin 2 → ℝ) (E : Fin 5 → Matrix B B ℝ) : ℝ :=
      (∑ i, ∑ a, ∑ b, tv (v i) a * E i a b * tv (v i) b) / (5 : ℝ)
    ∃ M, povm M ∧ ∀ v, (∀ i, v i 0 ^ 2 + v i 1 ^ 2 = 1) →
      ∀ E, povm E → score v E ≤ score poly M :=
  frozen_five_five_copies

theorem five_copy_exact_value :
    ∃ M, FrozenPOVM M ∧
      frozenSuccess 5 polygonFive M = ((10+5*Real.sqrt 2+Real.sqrt 5)/20)^2 ∧
      ∀ v : Fin 5 → Fin 2 → ℝ, (∀ i, v i 0^2+v i 1^2=1) →
        ∀ E, FrozenPOVM E → frozenSuccess 5 v E ≤ frozenSuccess 5 polygonFive M := by
  have href : fiveReferenceTrace 5 / 5 = (10+5*Real.sqrt 2+Real.sqrt 5)/20 := by
    rw [five_reference_trace_five]
    ring
  obtain ⟨M, hM, he⟩ := five_square_root_attains 5
  change frozenSuccess 5 polygonFive M = (fiveReferenceTrace 5/5)^2 at he
  rw [href] at he
  refine ⟨M,hM,he,?_⟩
  intro v hv E hE
  obtain ⟨θ, F, hF, hmono, hθ, hEq⟩ := five_sorted_score 5 v hv E hE
  obtain ⟨hgn, hsum⟩ := five_sorted_gaps θ hmono hθ
  rw [hEq,he,← href]
  by_cases hclose : ∃ i, fiveGaps θ i ≤ 1/3
  · obtain ⟨i,hi⟩ := hclose
    exact (five_gap_pair_upper 5 θ F hF i).trans (five_close_pair_one_third _ (hgn i) hi)
  · apply (five_average_score 5 θ F hF).trans
    have h := five_separated_trace_third (fiveGaps θ) (fun i => lt_of_not_ge (fun hi => hclose ⟨i,hi⟩)) hsum
    change (fiveGapTrace 5 (fiveGaps θ)/5)^2 ≤ _
    apply pow_le_pow_left₀ _ (div_le_div_of_nonneg_right h (by norm_num)) 2
    unfold fiveGapTrace fiveTraceRoot
    open scoped MatrixOrder in
    exact div_nonneg (CFC.sqrt_nonneg _).posSemidef.trace_nonneg (by norm_num)

end EB93
