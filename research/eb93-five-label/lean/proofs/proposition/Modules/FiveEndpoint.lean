import FiveConsumer

open Matrix BigOperators
open scoped MatrixOrder

namespace EB93

theorem frozenScore_relabel_sign {N : ℕ} (k : ℕ) (e : Fin N ≃ Fin N)
    (v u : Fin N → Fin 2 → ℝ) (s : Fin N → ℝ) (hs : ∀ i, s i^2=1)
    (hv : ∀ i j, v (e i) j = s i*u i j)
    (E : Fin N → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℝ) (hE : FrozenPOVM E) :
    FrozenPOVM (E ∘ e) ∧ frozenSuccess k v E = frozenSuccess k u (E ∘ e) := by
  have hv' (i : Fin N) (a : Fin k → Fin 2) :
      tensorColumn k (v (e i)) a = s i ^ k * tensorColumn k (u i) a := by
    simp [tensorColumn,hv,Finset.prod_mul_distrib]
  have hs' (i : Fin N) : (s i^k)^2=1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,hs,one_pow]
  refine ⟨⟨fun i => hE.1 (e i),fun i => hE.2.1 (e i),fun a b => ?_⟩,?_⟩
  · simpa only [Function.comp_apply,Equiv.sum_comp e (fun i => E i a b)] using hE.2.2 a b
  unfold frozenSuccess successNumerator
  congr 1
  calc
    _ = ∑ i, ∑ a, ∑ b, tensorColumn k (v (e i)) a * E (e i) a b *
        tensorColumn k (v (e i)) b := (Equiv.sum_comp e (fun i => ∑ a, ∑ b,
          tensorColumn k (v i) a * E i a b * tensorColumn k (v i) b)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [signals,Matrix.of_apply,Function.comp_apply,hv']
      linear_combination (norm := ring) (tensorColumn k (u i) a*E (e i) a b*
        tensorColumn k (u i) b)*hs' i

theorem five_sorted_score (k : ℕ) (v : Fin 5 → Fin 2 → ℝ)
    (hv : ∀ i, v i 0^2 + v i 1^2 = 1)
    (E : Fin 5 → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℝ) (hE : FrozenPOVM E) :
    ∃ θ : Fin 5 → ℝ, ∃ F, FrozenPOVM F ∧ Monotone θ ∧
      (∀ i, 0 ≤ θ i ∧ θ i < Real.pi) ∧
      frozenSuccess k v E = frozenSuccess k (fun i => angleVector (θ i)) F := by
  choose θ hθ₀ hθ₁ s hs hvs using fun i => unit_rebit_projective_angle (v i) (hv i)
  let e := Tuple.sort θ
  obtain ⟨hF, heq⟩ := frozenScore_relabel_sign k e v (fun i => angleVector (θ (e i))) (s ∘ e)
    (fun i => hs (e i)) (fun i => hvs (e i)) E hE
  exact ⟨θ ∘ e, E ∘ e, hF, Tuple.monotone_sort θ, fun i => ⟨hθ₀ (e i), hθ₁ (e i)⟩, heq⟩

theorem five_average_score (k : ℕ) (θ : Fin 5 → ℝ)
    (E : Fin 5 → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℝ) (hE : FrozenPOVM E) :
    let g := fiveGaps θ
    frozenSuccess k (fun i => angleVector (θ i)) E ≤
      (fiveTraceRoot (fiveParity k) ((∑ i, fiveGapPowers k g i)/5)
        ((∑ i, fivePairPowers k g i)/5) / 5)^2 := by
  dsimp only
  let X := signals k (fun i => angleVector (θ i))
  have h := score_le_of_uniform_gram_average X E hE (fiveShift (fiveParity k))
    (five_shift_orthogonal _ (five_parity_sq k)) (1/5) (by norm_num)
    (by norm_num) (fun p hp => by simpa using five_shift_diagonal _ (five_parity_sq k) p hp)
  dsimp only at h
  rw [show Xᵀ * X = _ from five_angle_gram k θ, five_average_gram _ (five_parity_sq k)] at h
  simpa [frozenSuccess, X, fiveTraceRoot] using h

/-- Any scalar comparison of the five-gap trace-root expressions proves the literal
five-label endpoint for that copy count in the full joint tensor space. -/
theorem frozen_five_of_scalar_trace_bound (k : ℕ) (hscalar : FiveScalarTraceBound k) :
    FrozenFive k := by
  obtain ⟨M, hM, hscore⟩ := five_square_root_attains k
  refine ⟨M, hM, fun v hv E hE => ?_⟩
  obtain ⟨θ, F, hF, hmono, hθ, heq⟩ := five_sorted_score k v hv E hE
  obtain ⟨hn, hsum⟩ := five_sorted_gaps θ hmono hθ
  rw [heq, hscore]
  apply (five_average_score k θ F hF).trans
  have hs := hscalar (fiveGaps θ) hn hsum
  apply pow_le_pow_left₀ _ (div_le_div_of_nonneg_right hs (by norm_num)) 2
  exact div_nonneg (CFC.sqrt_nonneg _).posSemidef.trace_nonneg (by norm_num)

end EB93
