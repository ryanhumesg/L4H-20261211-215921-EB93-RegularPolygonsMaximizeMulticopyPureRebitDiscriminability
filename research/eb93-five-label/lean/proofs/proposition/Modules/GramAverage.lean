import POVMBlock

open Matrix BigOperators

namespace EB93

section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

private theorem block_conjugate (Q G D Z : Matrix I I ℝ) :
    let B := fromBlocks Q 0 0 Q
    B * fromBlocks G Z Zᵀ D * Bᵀ =
      fromBlocks (Q*G*Qᵀ) (Q*Z*Qᵀ) (Q*Z*Qᵀ)ᵀ (Q*D*Qᵀ) := by
  simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, zero_mul, mul_zero,
    zero_add, add_zero, transpose_mul, transpose_transpose, Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] in
private theorem block_sum (G D Z : J → Matrix I I ℝ) :
    ∑ j, fromBlocks (G j) (Z j) (Z j)ᵀ (D j) =
      fromBlocks (∑ j, G j) (∑ j, Z j) (∑ j, Z j)ᵀ (∑ j, D j) := by
  ext (i | i) (k | k) <;> simp only [Matrix.sum_apply, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply]

/-- Simultaneous average of the two diagonal blocks keeps the off-diagonal
trace. This is the SDP form of the joint-concavity step. -/
theorem average_trace_certificate (G D Z : Matrix I I ℝ)
    (h : (fromBlocks G Z Zᵀ D).PosSemidef) (Q : J → Matrix I I ℝ)
    (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (c : ℝ) (hc : 0 ≤ c)
    (hnorm : c * (Fintype.card J : ℝ) = 1) :
    ∃ W : Matrix I I ℝ, W.trace = Z.trace ∧
      (fromBlocks (c • ∑ j, Q j * G * (Q j)ᵀ) W Wᵀ
        (c • ∑ j, Q j * D * (Q j)ᵀ)).PosSemidef := by
  refine ⟨c • ∑ j, Q j * Z * (Q j)ᵀ, ?_, ?_⟩
  · have ht (j : J) : (Q j * Z * (Q j)ᵀ).trace = Z.trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hQ, one_mul]
    rw [trace_smul, trace_sum]
    simp only [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
    rw [← mul_assoc, hnorm, one_mul]
  · have hp (j : J) :
        (fromBlocks (Q j*G*(Q j)ᵀ) (Q j*Z*(Q j)ᵀ) (Q j*Z*(Q j)ᵀ)ᵀ
          (Q j*D*(Q j)ᵀ)).PosSemidef := by
      rw [← block_conjugate]
      exact h.mul_mul_conjTranspose_same (fromBlocks (Q j) 0 0 (Q j))
    have hsum := posSemidef_sum (s := Finset.univ) (fun j _ => hp j)
    rw [block_sum] at hsum
    simpa only [fromBlocks_smul, transpose_smul] using hsum.smul hc

private theorem square_bound_from_block (G Z : Matrix I I ℝ) (c : ℝ)
    (hc : 0 < c) (h : (fromBlocks G Z Zᵀ (c • (1 : Matrix I I ℝ))).PosSemidef)
    (u : I → ℝ) :
    (Zᵀ *ᵥ u) ⬝ᵥ (Zᵀ *ᵥ u) ≤ c * (u ⬝ᵥ (G *ᵥ u)) := by
  classical
  let w := Zᵀ *ᵥ u
  let v : I → ℝ := (-c⁻¹) • w
  have hh := h.dotProduct_mulVec_nonneg (Sum.elim u v)
  rw [star_trivial, fromBlocks_mulVec] at hh
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, sumElim_dotProduct_sumElim,
    dotProduct_add, smul_mulVec, one_mulVec] at hh
  have hb : u ⬝ᵥ (Z *ᵥ v) = v ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have ht : 0 ≤ u ⬝ᵥ (G *ᵥ u) - c⁻¹ * (w ⬝ᵥ w) := by
    rw [hb] at hh
    change 0 ≤ u ⬝ᵥ (G *ᵥ u) + v ⬝ᵥ w + (v ⬝ᵥ w + v ⬝ᵥ (c • v)) at hh
    have hv : c • v = -w := by
      dsimp only [v]
      rw [smul_smul, mul_neg, mul_inv_cancel₀ hc.ne', neg_smul, one_smul]
    rw [hv, dotProduct_neg] at hh
    dsimp only [v] at hh
    rw [smul_dotProduct, smul_eq_mul, neg_mul, add_neg_cancel, add_zero] at hh
    exact hh
  have hh' := mul_le_mul_of_nonneg_left (sub_nonneg.mp ht) hc.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hh'

/-- A diagonalization gives the exact trace bound for any feasible Gram block
whose second diagonal block is a scalar multiple of the identity. -/
theorem trace_bound_uniform_block (G Z O : Matrix I I ℝ) (eigen : I → ℝ) (c : ℝ)
    (hc : 0 < c) (hO : Oᵀ*O=1) (hO' : O*Oᵀ=1)
    (hG : G=O*diagonal eigen*Oᵀ)
    (h : (fromBlocks G Z Zᵀ (c • (1 : Matrix I I ℝ))).PosSemidef) :
    Z.trace ≤ Real.sqrt c * ∑ i, Real.sqrt (eigen i) := by
  let W := Oᵀ*Z*O
  have ht : W.trace = Z.trace := by
    dsimp only [W]
    rw [trace_mul_comm, ← Matrix.mul_assoc, hO', one_mul]
  let D := diagonal eigen
  have hD : Oᵀ*G*O=D := by
    rw [hG]
    calc
      _ = (Oᵀ*O)*D*(Oᵀ*O) := by dsimp [D]; simp only [Matrix.mul_assoc]
      _ = _ := by simp [hO]
  have hs : Oᵀ * (c • (1 : Matrix I I ℝ)) * O = c • (1 : Matrix I I ℝ) := by
    rw [mul_smul_comm, mul_one, smul_mul_assoc, hO]
  have hW : (fromBlocks D W Wᵀ (c • (1 : Matrix I I ℝ))).PosSemidef := by
    have hh := h.mul_mul_conjTranspose_same (fromBlocks Oᵀ 0 0 Oᵀ)
    rw [show (fromBlocks Oᵀ 0 0 Oᵀ)ᴴ = (fromBlocks Oᵀ 0 0 Oᵀ)ᵀ from rfl,
      block_conjugate, transpose_transpose, hD, hs] at hh
    exact hh
  rw [← ht, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := square_bound_from_block D W c hc hW (Pi.single i 1)
  rw [mulVec_single_one, mulVec_single_one, single_dotProduct, one_mul] at hh
  simp only [dotProduct, Matrix.col_apply, Matrix.transpose_apply, D, diagonal_apply_eq] at hh
  have hle : (W i i)^2 ≤ c * eigen i :=
    (by
      simpa [pow_two] using Finset.single_le_sum
        (s := Finset.univ) (f := fun j => W i j * W i j)
        (fun j _ => mul_self_nonneg (W i j)) (Finset.mem_univ i) :
      (W i i)^2 ≤ ∑ j, W i j * W i j).trans hh
  have hpos : 0 ≤ c * eigen i := (sq_nonneg _).trans hle
  exact (Real.le_sqrt_of_sq_le hle).trans_eq (Real.sqrt_mul hc.le _)

end

end EB93
