import TailCurvature
import TailSpectral
import FiveAllSmall
import FiveEndpointExact
import SixEndpoint
import SevenEndpoint

open Set Matrix BigOperators

namespace EB93

theorem tail_separated_trace (k : ℕ) (hk : 14 ≤ k) :
    FiveSeparatedTraceBound k (Real.pi/6) := by
  intro g hg hsum
  obtain ⟨ha,hb,hab⟩ := tail_separated_gap_means k hk g (fun i => (hg i).le) hsum
  obtain ⟨ha₀,haU,hb₀,hbU⟩ := tail_power_bounds k hk
  obtain ⟨href,hA,hAB,_⟩ := tail_spectral_data (k % 2 = 1) ha₀ haU hb₀ hbU
  have hG := five_mean_gram_psd k g hsum
  rw [copy_parity] at hG
  have ht := copy_trace_tangent _ _ _ _ _ (copy_eig_nonneg _ _ _ hG) href
  apply sub_nonpos.mp
  change fiveTraceRoot (fiveParity k) (gapMean k g) (pairMean k g) -
    fiveTraceRoot (fiveParity k) (pentagonCos^k) (pentagonCosTwo^k) ≤ 0
  rw [copy_parity]
  apply ht.trans
  let A := copySlopeA (k % 2 = 1) (pentagonCos^k) (pentagonCosTwo^k)
  let B := copySlopeB (k % 2 = 1) (pentagonCos^k) (pentagonCosTwo^k)
  change A*(gapMean k g-pentagonCos^k)+B*(pairMean k g-pentagonCosTwo^k) ≤ 0
  by_cases hB : B ≤ 0
  · exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hA.le (sub_nonneg.mpr ha))
      (mul_nonpos_of_nonpos_of_nonneg hB (sub_nonneg.mpr hb))
  · have h₁ := mul_le_mul_of_nonneg_left hab (le_of_not_ge hB)
    have h₂ := mul_nonpos_of_nonpos_of_nonneg (show A+2*B ≤ 0 from hAB.le) (sub_nonneg.mpr ha)
    linarith only [h₁,h₂]

theorem frozen_five_large_copies (k : ℕ) (hk : 14 ≤ k) : FrozenFive k :=
  frozen_five_of_gap_bounds k (Real.pi/6) (tail_separated_trace k hk) (tail_close_pair k hk)

theorem frozen_five_all_copies (k : ℕ) (hk : 0 < k) : FrozenFive k := by
  by_cases h₁ : k ≤ 4
  · exact frozen_five_up_to_four k hk h₁
  by_cases h₂ : k ≤ 7
  · have h := show 5 ≤ k by omega
    interval_cases k
    · exact frozen_five_five_copies
    · exact frozen_five_six_copies
    · exact frozen_five_seven_copies
  by_cases h₃ : k ≤ 13
  · exact frozen_five_middle_copies k (by omega) h₃
  · exact frozen_five_large_copies k (by omega)

/-- The literal frozen target at five labels, with every positive copy count. -/
theorem literal_five_all_copies (k : ℕ) (hk : 0 < k) :
    let B := Fin k → Fin 2
    let poly : Fin 5 → Fin 2 → ℝ := fun i j =>
      let angle := Real.pi * (i.val : ℝ) / (5 : ℝ)
      if j.val = 0 then Real.cos angle else Real.sin angle
    let tv (v : Fin 2 → ℝ) (a : B) : ℝ := ∏ t : Fin k, v (a t)
    let povm (E : Fin 5 → Matrix B B ℝ) : Prop :=
      (∀ i a b, E i a b = E i b a) ∧
      (∀ i (x : B → ℝ), 0 ≤ ∑ a, ∑ b, x a * E i a b * x b) ∧
      ∀ a b, ∑ i, E i a b = if a = b then 1 else 0
    let score (v : Fin 5 → Fin 2 → ℝ) (E : Fin 5 → Matrix B B ℝ) : ℝ :=
      (∑ i, ∑ a, ∑ b, tv (v i) a * E i a b * tv (v i) b) / (5 : ℝ)
    ∃ M, povm M ∧ ∀ v, (∀ i, v i 0 ^ 2 + v i 1 ^ 2 = 1) →
      ∀ E, povm E → score v E ≤ score poly M :=
  frozen_five_all_copies k hk

theorem five_all_copies_exact_value (k : ℕ) (hk : 0 < k) :
    ∃ M, FrozenPOVM M ∧ frozenSuccess k polygonFive M = (fiveReferenceTrace k/5)^2 ∧
      ∀ v : Fin 5 → Fin 2 → ℝ, (∀ i, v i 0^2 + v i 1^2 = 1) →
        ∀ E, FrozenPOVM E → frozenSuccess k v E ≤ frozenSuccess k polygonFive M := by
  obtain ⟨M₁,hM₁,hMax⟩ := frozen_five_all_copies k hk
  obtain ⟨M,hM,hvalue⟩ := five_square_root_attains k
  have hmaxValue : frozenSuccess k polygonFive M₁ ≤ frozenSuccess k polygonFive M := by
    let θ : Fin 5 → ℝ := fun i => Real.pi * (i.val : ℝ) / 5
    have hpoly : polygonFive = fun i => angleVector (θ i) := funext five_polygon_angles
    have hgap (i : Fin 5) : fiveGaps θ i = Real.pi / 5 := by
      fin_cases i <;> norm_num [fiveGaps,θ] <;> ring
    have hu := five_average_score k θ M₁ hM₁
    rw [← hpoly] at hu
    change frozenSuccess k polygonFive M₁ ≤ (fiveGapTrace k (fiveGaps θ)/5)^2 at hu
    have htrace : fiveGapTrace k (fiveGaps θ) = fiveReferenceTrace k := by
      unfold fiveGapTrace fiveReferenceTrace
      simp [fiveGapPowers,fivePairPowers,hgap,nsmul_eq_mul,two_mul]
    change frozenSuccess k polygonFive M = (fiveReferenceTrace k/5)^2 at hvalue
    rwa [htrace,← hvalue] at hu
  exact ⟨M,hM,hvalue,fun _ hv _ hE => (hMax _ hv _ hE).trans hmaxValue⟩

end EB93
