import GapQuadratic

open Matrix BigOperators

namespace EB93

theorem five_mean_gram_psd (k : ℕ) (g : Fin 5 → ℝ) (h : ∑ i,g i = Real.pi) :
    (fiveGram (fiveParity k) (gapMean k g) (pairMean k g)).PosSemidef := by
  let θ : Fin 5 → ℝ := ![0,g 0,g 0+g 1,g 0+g 1+g 2,g 0+g 1+g 2+g 3]
  have hsum : g 0 + g 1 + g 2 + g 3 + g 4 = Real.pi := by
    simpa [Fin.sum_univ_succ,add_assoc] using h
  have hg : fiveGaps θ = g := by
    funext i
    fin_cases i <;> dsimp [fiveGaps,θ] <;> linarith only [hsum]
  let X := signals k (fun i => angleVector (θ i))
  have hX : Xᴴ * X =
      fiveAngleGram (fun _ => fiveParity k) (fiveGapPowers k g) (fivePairPowers k g) := by
    rw [conjTranspose_eq_transpose_of_trivial, show Xᵀ * X = _ from five_angle_gram k θ, hg]
  unfold gapMean pairMean
  rw [← five_average_gram _ (five_parity_sq k), ← hX]
  apply PosSemidef.smul _ (by norm_num)
  apply posSemidef_sum
  intro j _
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_conjTranspose_mul_self X).mul_mul_conjTranspose_same _

private theorem eigenvalue_nonnegative {G : Matrix (Fin 5) (Fin 5) ℝ} (hG : G.PosSemidef)
    (v : Fin 5 → ℝ) (hv : v 0 = 1) (z : ℝ) (he : G *ᵥ v = z • v) : 0 ≤ z := by
  have h := hG.dotProduct_mulVec_nonneg v
  rw [he, dotProduct_smul] at h
  have hp : 0 < star v ⬝ᵥ v := by
    have h₁ := Finset.single_le_sum (s := Finset.univ) (f := fun i => v i * v i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ 0)
    rw [hv,one_mul] at h₁
    simp only [dotProduct,Pi.star_apply,star_trivial]
    exact zero_lt_one.trans_le h₁
  exact nonneg_of_mul_nonneg_left h (by simpa using hp)

theorem five_odd_gram_eigenvalues_nonneg (a b : ℝ) (h : (fiveGram (-1) a b).PosSemidef) :
    0 ≤ 1-2*a+2*b ∧ 0 ≤ 1-2*pentagonCosTwo*a-2*pentagonCos*b ∧
      0 ≤ 1+2*pentagonCos*a+2*pentagonCosTwo*b := by
  let v0 : Fin 5 → ℝ := ![1,-1,1,-1,1]
  let v1 : Fin 5 → ℝ := ![1,-pentagonCosTwo,-pentagonCos,pentagonCos,pentagonCosTwo]
  let v2 : Fin 5 → ℝ := ![1,pentagonCos,pentagonCosTwo,-pentagonCosTwo,-pentagonCos]
  refine ⟨eigenvalue_nonnegative h v0 rfl _ ?_, eigenvalue_nonnegative h v1 rfl _ ?_,
    eigenvalue_nonnegative h v2 rfl _ ?_⟩
  · funext i
    fin_cases i <;> norm_num [fiveGram,v0,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
  · funext i
    fin_cases i <;> norm_num [fiveGram,v1,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    all_goals rw [pentagonCos_eq,pentagonCosTwo_eq]
    all_goals ring_nf
    all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
    all_goals ring
  · funext i
    fin_cases i <;> norm_num [fiveGram,v2,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    all_goals rw [pentagonCos_eq,pentagonCosTwo_eq]
    all_goals ring_nf
    all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
    all_goals ring

end EB93
