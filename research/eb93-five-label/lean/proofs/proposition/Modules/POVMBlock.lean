import FrozenPOVM
import Mathlib.Data.Matrix.Block

open Matrix BigOperators

namespace EB93

section
variable {n I : Type*} [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]

omit [DecidableEq n] in
private theorem qform (A : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, x i * A i j * x j := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

omit [DecidableEq n] [DecidableEq I] in
private theorem bilinear (A : Matrix n I ℝ) (x : n → ℝ) (y : I → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (Aᵀ *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

omit [DecidableEq n] [DecidableEq I] in
private theorem gram_qform (A : Matrix n I ℝ) (x : I → ℝ) :
    x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← mulVec_mulVec, bilinear Aᵀ, transpose_transpose]

/-- A POVM supplies an SDP feasible block with trace equal to the square
root of the unnormalized discrimination score. -/
theorem povm_block_certificate [Nonempty I] (X : Matrix n I ℝ) (E : I → Matrix n n ℝ)
    (hE : FrozenPOVM E) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      ∃ Z : Matrix I I ℝ,
        (fromBlocks (Xᵀ * X) Z Zᵀ (diagonal p)).PosSemidef ∧
        Z.trace = Real.sqrt (successNumerator X E) := by
  let b : I → ℝ := fun i => X.col i ⬝ᵥ (E i *ᵥ X.col i)
  have hsum : (∑ i, b i) = successNumerator X E := by
    unfold successNumerator
    exact Finset.sum_congr rfl (fun i _ => qform (E i) (X.col i))
  obtain ⟨hps, hEE⟩ := (frozenPOVM_iff E).mp hE
  have hb (i : I) : 0 ≤ b i := by
    simpa only [star_trivial] using (hps i).dotProduct_mulVec_nonneg (X.col i)
  let S := ∑ i, b i
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => hb i)
  by_cases hzero : S = 0
  · let p : I → ℝ := fun _ => (Fintype.card I : ℝ)⁻¹
    have hp : ∀ i, 0 ≤ p i := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    have hcard : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    refine ⟨p,hp,?_,0,?_ ,?_⟩
    · simp [p, nsmul_eq_mul, hcard]
    · apply PosSemidef.of_dotProduct_mulVec_nonneg
      · apply IsHermitian.fromBlocks
        · exact (posSemidef_conjTranspose_mul_self X).isHermitian
        · simp
        · exact (PosSemidef.diagonal hp).isHermitian
      · intro x
        let u := x ∘ Sum.inl
        let v := x ∘ Sum.inr
        have hx : x = Sum.elim u v := by ext (i | i) <;> rfl
        rw [star_trivial, fromBlocks_mulVec]
        conv_rhs => arg 1; rw [hx]
        simp only [transpose_zero, zero_mulVec, add_zero, zero_add,
          sumElim_dotProduct_sumElim]
        have hG : (Xᵀ * X).PosSemidef := posSemidef_conjTranspose_mul_self X
        change 0 ≤ u ⬝ᵥ ((Xᵀ * X) *ᵥ u) + v ⬝ᵥ (diagonal p *ᵥ v)
        exact add_nonneg (hG.dotProduct_mulVec_nonneg u)
          ((PosSemidef.diagonal hp).dotProduct_mulVec_nonneg v)
    · rw [← hsum]
      change (0 : Matrix I I ℝ).trace = Real.sqrt S
      simp [hzero]
  have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
  let p : I → ℝ := fun i => b i / S
  let Z : Matrix I I ℝ := (Real.sqrt S)⁻¹ •
    (Xᵀ * Matrix.of (fun a i => (E i *ᵥ X.col i) a))
  refine ⟨p,fun i => div_nonneg (hb i) hS,?_,Z,?_,?_⟩
  · change (∑ i, b i / S) = 1
    rw [← Finset.sum_div]
    exact div_self hzero
  · have hZ : ∀ i j, Z i j = (Real.sqrt S)⁻¹ *
        (X.col i ⬝ᵥ (E j *ᵥ X.col j)) := by
      intro i j
      rfl
    have hform (u v : I → ℝ) :
        u ⬝ᵥ (Z *ᵥ v) = ∑ j, (Real.sqrt S)⁻¹ * v j *
          ((X *ᵥ u) ⬝ᵥ (E j *ᵥ X.col j)) := by
      rw [bilinear]
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro j _
      change v j * (∑ i, Z i j * u i) = _
      simp_rw [hZ]
      simp only [dotProduct, Matrix.mulVec, Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      ring
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · apply IsHermitian.fromBlocks
      · exact (posSemidef_conjTranspose_mul_self X).isHermitian
      · simp
      · exact (PosSemidef.diagonal fun i => div_nonneg (hb i) hS).isHermitian
    · intro x
      let u := x ∘ Sum.inl
      let v := x ∘ Sum.inr
      let w := X *ᵥ u
      have hx : x = Sum.elim u v := by ext (i | i) <;> rfl
      rw [star_trivial, fromBlocks_mulVec]
      conv_rhs => arg 1; rw [hx]
      rw [sumElim_dotProduct_sumElim]
      change 0 ≤ u ⬝ᵥ ((Xᵀ * X) *ᵥ u + Z *ᵥ v) +
        v ⬝ᵥ (Zᵀ *ᵥ u + diagonal p *ᵥ v)
      rw [dotProduct_add, dotProduct_add, ← bilinear Z, gram_qform]
      have hEw : (∑ j, w ⬝ᵥ (E j *ᵥ w)) = w ⬝ᵥ w := by
        rw [← dotProduct_sum, ← Matrix.sum_mulVec, hEE, one_mulVec]
      have hpv : v ⬝ᵥ (diagonal p *ᵥ v) = ∑ j, ((Real.sqrt S)⁻¹ * v j)^2 * b j := by
        simp only [mulVec_diagonal, dotProduct, p]
        apply Finset.sum_congr rfl
        intro j _
        have hrt : Real.sqrt S ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
        field_simp [hrt, hzero]
        rw [Real.sq_sqrt hS]
      change 0 ≤ w ⬝ᵥ w + u ⬝ᵥ (Z *ᵥ v) +
        (u ⬝ᵥ (Z *ᵥ v) + v ⬝ᵥ (diagonal p *ᵥ v))
      rw [← hEw, hform, hpv, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_nonneg
      intro j _
      let t := (Real.sqrt S)⁻¹ * v j
      have ht : 0 ≤ (w + t • X.col j) ⬝ᵥ (E j *ᵥ (w + t • X.col j)) := by
        simpa only [star_trivial] using (hps j).dotProduct_mulVec_nonneg (w + t • X.col j)
      have hsym : (E j)ᵀ = E j := (hps j).isHermitian
      have hcross : X.col j ⬝ᵥ (E j *ᵥ w) = w ⬝ᵥ (E j *ᵥ X.col j) := by
        rw [bilinear, hsym]
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross] at ht
      change 0 ≤ w ⬝ᵥ (E j *ᵥ w) + t * (w ⬝ᵥ (E j *ᵥ X.col j)) +
        (t * (w ⬝ᵥ (E j *ᵥ X.col j)) + t^2 * (X.col j ⬝ᵥ (E j *ᵥ X.col j)))
      nlinarith only [ht]
  · rw [← hsum]
    change Z.trace = Real.sqrt S
    have ht : Z.trace = (Real.sqrt S)⁻¹ * S := by
      unfold Z
      rw [trace_smul]
      rfl
    rw [ht]
    have hrt : Real.sqrt S ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    field_simp
    exact (Real.sq_sqrt hS).symm

end

end EB93
