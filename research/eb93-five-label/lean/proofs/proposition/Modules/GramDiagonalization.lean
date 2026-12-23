import FrozenPOVM
import TwoBasesScalar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Matrix BigOperators

namespace EB93

section Gram

variable {n I : Type*} [Fintype n] [Fintype I] [DecidableEq n] [DecidableEq I]

private theorem inverseRoot_product (t : ℝ) (ht : 0 ≤ t) :
    (Real.sqrt t)⁻¹ * t = Real.sqrt t := by
  by_cases h : t = 0
  · simp [h]
  have hs : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (lt_of_le_of_ne ht (Ne.symm h)))
  field_simp
  exact (Real.sq_sqrt ht).symm

/-- Explicit diagonalization data suffice to synthesize the physical measurement.
The reciprocal of a zero square root is zero. -/
theorem optimal_frozenPOVM_of_diagonalization [Nonempty I] (X : Matrix n I ℝ)
    (O : Matrix I I ℝ) (eigen : I → ℝ) (d : ℝ)
    (hO : Oᵀ * O = 1) (hO' : O * Oᵀ = 1)
    (heigen : ∀ i, 0 ≤ eigen i) (hG : Xᵀ * X = O * diagonal eigen * Oᵀ)
    (hd : ∀ i, (O * diagonal (fun j => Real.sqrt (eigen j)) * Oᵀ) i i = d) :
    ∃ M, FrozenPOVM M ∧ successNumerator X M = (Fintype.card I : ℝ) * d^2 ∧
      ∀ E, FrozenPOVM E → successNumerator X E ≤ successNumerator X M := by
  let r : I → ℝ := fun i => Real.sqrt (eigen i)
  let W := X * O
  let F := W * diagonal (fun i => (r i)⁻¹)
  let U := F * Oᵀ
  let S := diagonal (fun i => Real.sqrt (r i)) * Oᵀ
  have hW : Wᵀ * W = diagonal eigen := by
    dsimp only [W]
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Oᵀ, hG]
    simp [← Matrix.mul_assoc, hO]
    rw [Matrix.mul_assoc, hO, mul_one]
  have hS : Sᵀ * S = O * diagonal r * Oᵀ := by
    dsimp only [S]
    rw [transpose_mul, transpose_transpose, diagonal_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc O, diagonal_mul_diagonal]
    have hs : (fun i => Real.sqrt (r i) * Real.sqrt (r i)) = r := by
      funext i
      exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
    rw [hs]
  have hFD : F * diagonal r = W := by
    rw [show F = W * diagonal (fun i => (r i)⁻¹) from rfl, Matrix.mul_assoc,
      diagonal_mul_diagonal]
    ext a i
    rw [mul_diagonal]
    by_cases hi : r i = 0
    · have heigeni : eigen i = 0 := (Real.sqrt_eq_zero (heigen i)).mp hi
      have hw : ∑ j, W j i ^ 2 = 0 := by
        simpa [mul_apply, pow_two, heigeni] using congrArg (fun A : Matrix I I ℝ => A i i) hW
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ (Finset.univ : Finset n)) => sq_nonneg (W j i))).mp hw a (by simp)
      have ha : W a i = 0 := by nlinarith only [hz]
      simp [ha]
    · simp [hi]
  have hFW : Fᵀ * W = diagonal r := by
    dsimp only [F]
    rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, hW, diagonal_mul_diagonal]
    congr 1
    funext i
    exact inverseRoot_product (eigen i) (heigen i)
  have hP : (1 - U * Uᵀ).PosSemidef := by
    have hU : U * Uᵀ = F * Fᵀ := by
      dsimp only [U]
      rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ,
        hO]
      simp
    have hIdem : (F * Fᵀ) * (F * Fᵀ) = F * Fᵀ := by
      have hX : Fᵀ * F = diagonal r * diagonal (fun i => (r i)⁻¹) := by
        rw [show F = W * diagonal (fun i => (r i)⁻¹) from rfl, ← Matrix.mul_assoc, hFW]
      rw [Matrix.mul_assoc F, ← Matrix.mul_assoc Fᵀ, hX, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hFD]
    rw [hU]
    have ht : (F * Fᵀ)ᵀ = F * Fᵀ := by simp only [transpose_mul, transpose_transpose]
    have hQ : (1 - F * Fᵀ) * (1 - F * Fᵀ)ᵀ = 1 - F * Fᵀ := by
      simp only [transpose_sub, transpose_one, ht, Matrix.mul_sub,
        Matrix.sub_mul, one_mul, mul_one, hIdem, sub_self, sub_zero]
    rw [← hQ]
    exact posSemidef_self_mul_conjTranspose (1 - F * Fᵀ)
  refine optimal_frozenPOVM_of_gram_factor X U S d ?_ ?_ hP ?_
  · rw [hS, show U = F * Oᵀ from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc F, hO]
    have hu : F * (1 : Matrix I I ℝ) = F := by simp
    rw [hu, hFD]
    dsimp only [W]
    simp [Matrix.mul_assoc, hO']
  · rw [hS, show U = F * Oᵀ from rfl, transpose_mul, transpose_transpose,
      Matrix.mul_assoc]
    have hx : X = W * Oᵀ := by
      dsimp only [W]
      simp [Matrix.mul_assoc, hO']
    rw [hx, ← Matrix.mul_assoc Fᵀ, hFW, ← Matrix.mul_assoc]
  · simpa only [hS] using hd

end Gram

theorem tensor_gram {N : ℕ} (k : ℕ) (v : Fin N → Fin 2 → ℝ) (i j : Fin N) :
    ((signals k v)ᵀ * signals k v) i j =
      (v i 0 * v j 0 + v i 1 * v j 1)^k := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signals, Matrix.of_apply, tensorColumn,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset Finset.univ (fun _ b => v i b * v j b)]
  simp [Fin.sum_univ_two]

noncomputable def polygonFour (i : Fin 4) (j : Fin 2) : ℝ :=
  let angle := Real.pi * (i.val : ℝ) / (4 : ℝ)
  if j.val = 0 then Real.cos angle else Real.sin angle

/-- The four-label restriction of the literal admitted proposition. -/
def FrozenFour (k : ℕ) (P : (Fin 4 → Fin 2 → ℝ) → Prop) : Prop :=
  ∃ M, FrozenPOVM M ∧
    ∀ v : Fin 4 → Fin 2 → ℝ, P v → (∀ i, v i 0 ^ 2 + v i 1 ^ 2 = 1) →
      ∀ E, FrozenPOVM E → frozenSuccess k v E ≤ frozenSuccess k polygonFour M

end EB93
