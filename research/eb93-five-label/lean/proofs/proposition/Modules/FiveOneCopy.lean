import FiveReference

open Matrix BigOperators
open scoped MatrixOrder

namespace EB93

/-- The ambient dimension bound for a complete POVM on arbitrary unit signal columns. -/
theorem successNumerator_le_dimension {n I : Type*} [Fintype n] [DecidableEq n] [Fintype I]
    (X : Matrix n I ℝ) (M : I → Matrix n n ℝ) (hM : FrozenPOVM M)
    (hX : ∀ i, (∑ a, (X a i)^2) = 1) :
    successNumerator X M ≤ Fintype.card n := by
  obtain ⟨hpos, hsum⟩ := (frozenPOVM_iff M).mp hM
  have hdual (i : I) : ((1 : Matrix n n ℝ) - vecMulVec (X.col i) (X.col i)).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (PosSemidef.one : (1 : Matrix n n ℝ).PosSemidef).isHermitian.sub
        (posSemidef_vecMulVec_self_star (X.col i)).isHermitian
    · intro x
      have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (X.col i)
      rw [show (∑ j, (X.col i j)^2) = 1 from hX i, mul_one] at hc
      rw [star_trivial, sub_mulVec, dotProduct_sub, one_mulVec, vecMulVec_mulVec,
        dotProduct_smul, dotProduct_comm (X.col i) x]
      change 0 ≤ x ⬝ᵥ x - (x ⬝ᵥ X.col i) * (x ⬝ᵥ X.col i)
      exact sub_nonneg.mpr (by simpa only [dotProduct, smul_eq_mul, pow_two] using hc)
  have ht (i : I) : 0 ≤ (M i * ((1 : Matrix n n ℝ) -
      vecMulVec (X.col i) (X.col i))).trace := by
    obtain ⟨V,hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hpos i).nonneg
    rw [hV, ← trace_mul_cycle, star_eq_conjTranspose]
    exact ((hdual i).mul_mul_conjTranspose_same V).trace_nonneg
  calc
    _ = ∑ i, (M i * vecMulVec (X.col i) (X.col i)).trace := by
      unfold successNumerator
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
      simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
      rfl
    _ ≤ ∑ i, (M i).trace := by
      apply Finset.sum_le_sum
      intro i _
      have h := ht i
      rwa [Matrix.mul_sub, trace_sub, mul_one, sub_nonneg] at h
    _ = _ := by rw [← trace_sum, hsum]; simp

theorem frozen_five_one_copy : FrozenFive 1 := by
  obtain ⟨M,hM,hscore⟩ := five_square_root_attains 1
  change frozenSuccess 1 polygonFive M = (fiveReferenceTrace 1 / 5)^2 at hscore
  rw [five_reference_trace_one] at hscore
  have hval : (2 * Real.sqrt (5/2)/5)^2 = (2:ℝ)/5 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤5/2)]
    norm_num
  rw [hval] at hscore
  refine ⟨M,hM,fun v hv E hE => ?_⟩
  rw [hscore]
  let X := signals 1 v
  have hX (i : Fin 5) : (∑ a, (X a i)^2) = 1 := by
    have hg := tensor_gram 1 v i i
    rw [pow_one, ← pow_two, ← pow_two, hv] at hg
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hg
  have hh := successNumerator_le_dimension X E hE hX
  have hc : Fintype.card (Fin 1 → Fin 2) = 2 := by simp
  rw [hc] at hh
  exact div_le_div_of_nonneg_right hh (by norm_num)

end EB93
