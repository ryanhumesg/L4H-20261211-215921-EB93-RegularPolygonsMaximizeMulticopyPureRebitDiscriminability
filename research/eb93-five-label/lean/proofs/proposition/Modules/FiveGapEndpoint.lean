import FiveEndpoint
import FivePair

open Matrix BigOperators

namespace EB93

noncomputable def fiveReferenceTrace (k : ℕ) : ℝ :=
  fiveTraceRoot (fiveParity k) (Real.cos (Real.pi/5)^k) (Real.cos (2*(Real.pi/5))^k)

noncomputable def fiveGapTrace (k : ℕ) (g : Fin 5 → ℝ) : ℝ :=
  fiveTraceRoot (fiveParity k) ((∑ i, fiveGapPowers k g i)/5)
    ((∑ i, fivePairPowers k g i)/5)

def FiveSeparatedTraceBound (k : ℕ) (ℓ : ℝ) : Prop :=
  ∀ g : Fin 5 → ℝ, (∀ i, ℓ < g i) → (∑ i, g i) = Real.pi →
    fiveGapTrace k g ≤ fiveReferenceTrace k

def FiveClosePairBound (k : ℕ) (ℓ : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ ℓ →
    (4 + Real.sqrt (1 - (Real.cos t ^ k)^2))/5 ≤ (fiveReferenceTrace k/5)^2

private theorem angle_tensor_gram_five (k : ℕ) (θ : Fin 5 → ℝ) (i j : Fin 5) :
    let X := signals k (fun i => angleVector (θ i))
    (Xᵀ * X) i j = Real.cos (θ i - θ j)^k := by
  dsimp only
  rw [tensor_gram]
  simp [angleVector, Real.cos_sub]

theorem five_gap_pair_upper (k : ℕ) (θ : Fin 5 → ℝ)
    (E : Fin 5 → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℝ) (hE : FrozenPOVM E)
    (i : Fin 5) :
    frozenSuccess k (fun i => angleVector (θ i)) E ≤
      (4 + Real.sqrt (1 - (Real.cos (fiveGaps θ i) ^ k)^2))/5 := by
  let X := signals k (fun i => angleVector (θ i))
  have hgram (a b : Fin 5) : (Xᵀ * X) a b = Real.cos (θ a - θ b)^k :=
    angle_tensor_gram_five k θ a b
  have hunit (j : Fin 5) : (Xᵀ * X) j j = 1 := by simp [hgram]
  have he : i ≠ i+1 := by fin_cases i <;> decide
  have habs : |(Xᵀ * X) i (i+1)| ≤ 1 := by
    rw [hgram, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have hu := pair_upper_five X E hE hunit i (i+1) he habs
  change frozenSuccess k (fun i => angleVector (θ i)) E ≤ _ at hu
  rw [hgram] at hu
  have hgap : (Real.cos (θ i - θ (i+1))^k)^2 = (Real.cos (fiveGaps θ i)^k)^2 := by
    have hcos (a b : ℝ) : Real.cos (a-b) = Real.cos (b-a) := by
      rw [← neg_sub b a, Real.cos_neg]
    fin_cases i
    · exact congrArg (fun x : ℝ => (x^k)^2) (hcos _ _)
    · exact congrArg (fun x : ℝ => (x^k)^2) (hcos _ _)
    · exact congrArg (fun x : ℝ => (x^k)^2) (hcos _ _)
    · exact congrArg (fun x : ℝ => (x^k)^2) (hcos _ _)
    · change (Real.cos (θ 4 - θ 0)^k)^2 = (Real.cos (Real.pi + θ 0 - θ 4)^k)^2
      rw [show Real.pi + θ 0 - θ 4 = Real.pi - (θ 4 - θ 0) by ring,
        Real.cos_pi_sub, neg_pow, mul_pow, ← pow_mul (-1 : ℝ), Nat.mul_comm k 2,
        pow_mul, neg_sq]
      simp
  rwa [hgap] at hu

/-- This version matches the scope of the interval and tail calculations. The small-gap
premise is purely scalar. It is consumed by the physical pair bound, before the
spectral-trace comparison on separated gaps. -/
theorem frozen_five_of_gap_bounds (k : ℕ) (ℓ : ℝ) (hsep : FiveSeparatedTraceBound k ℓ)
    (hclose : FiveClosePairBound k ℓ) : FrozenFive k := by
  obtain ⟨M, hM, hscore⟩ := five_square_root_attains k
  refine ⟨M, hM, fun v hv E hE => ?_⟩
  obtain ⟨θ, F, hF, hmono, hθ, heq⟩ := five_sorted_score k v hv E hE
  obtain ⟨hn, hsum⟩ := five_sorted_gaps θ hmono hθ
  rw [heq, hscore]
  change _ ≤ (fiveReferenceTrace k/5)^2
  by_cases hc : ∃ i, fiveGaps θ i ≤ ℓ
  · obtain ⟨i, hi⟩ := hc
    exact (five_gap_pair_upper k θ F hF i).trans (hclose _ (hn i) hi)
  · have hs := hsep (fiveGaps θ) (fun i => lt_of_not_ge (fun hi => hc ⟨i, hi⟩)) hsum
    apply (five_average_score k θ F hF).trans
    change (fiveGapTrace k (fiveGaps θ)/5)^2 ≤ _
    open scoped MatrixOrder in
    apply pow_le_pow_left₀ _ (div_le_div_of_nonneg_right hs (by norm_num)) 2
    open scoped MatrixOrder in
    unfold fiveGapTrace fiveTraceRoot
    exact div_nonneg (CFC.sqrt_nonneg _).posSemidef.trace_nonneg (by norm_num)

end EB93
