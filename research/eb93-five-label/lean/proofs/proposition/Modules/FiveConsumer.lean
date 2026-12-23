import FiveGeometry
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

open Matrix BigOperators
open scoped MatrixOrder

namespace EB93

section TraceRoot

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem gram_sqrt_spectral {G : Matrix I I ℝ} (hG : G.PosSemidef) :
    let O : Matrix I I ℝ := hG.isHermitian.eigenvectorUnitary
    CFC.sqrt G = O * diagonal (fun i => Real.sqrt (hG.isHermitian.eigenvalues i)) * Oᵀ := by
  dsimp only
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ G hG.nonneg, hG.isHermitian.cfc_eq,
    Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hfun : (RCLike.ofReal ∘ (fun x : ℝ => (NNReal.sqrt x.toNNReal : ℝ)) ∘
      hG.isHermitian.eigenvalues : I → ℝ) =
      (fun i => Real.sqrt (hG.isHermitian.eigenvalues i)) := by
    funext i
    rw [RCLike.ofReal_real_eq_id]
    simp only [Function.comp_apply, id_eq, Real.coe_sqrt,
      Real.coe_toNNReal _ (hG.eigenvalues_nonneg i)]
  rw [hfun]

theorem gram_sqrt_trace {G : Matrix I I ℝ} (hG : G.PosSemidef) :
    (CFC.sqrt G).trace = ∑ i, Real.sqrt (hG.isHermitian.eigenvalues i) := by
  let O : Matrix I I ℝ := hG.isHermitian.eigenvectorUnitary
  have hO : Oᵀ * O = 1 := Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary
  rw [gram_sqrt_spectral hG, trace_mul_comm, ← Matrix.mul_assoc, hO, one_mul,
    trace_diagonal]

/-- Trace-root comparison for an arbitrary finite orthogonal average with uniform weights. -/
theorem score_le_of_uniform_gram_average {n J : Type*} [Fintype n] [DecidableEq n]
    [Nonempty I] [Fintype J] (X : Matrix n I ℝ) (E : I → Matrix n n ℝ)
    (hE : FrozenPOVM E) (Q : J → Matrix I I ℝ)
    (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (c : ℝ) (hc : 0 ≤ c)
    (hcJ : c * (Fintype.card J : ℝ) = 1)
    (huniform : ∀ p : I → ℝ, (∑ j,p j) = 1 →
      c • (∑ j, Q j * diagonal p * (Q j)ᵀ) = ((Fintype.card I : ℝ)⁻¹) • 1) :
    let G := c • ∑ j, Q j * (Xᵀ * X) * (Q j)ᵀ
    successNumerator X E / (Fintype.card I : ℝ) ≤
      ((CFC.sqrt G).trace / (Fintype.card I : ℝ))^2 := by
  dsimp only
  let G := c • ∑ j, Q j * (Xᵀ * X) * (Q j)ᵀ
  have hG : G.PosSemidef :=
    (posSemidef_sum (s := Finset.univ) (fun j _ =>
      (posSemidef_conjTranspose_mul_self X).mul_mul_conjTranspose_same (Q j))).smul hc
  let O : Matrix I I ℝ := hG.isHermitian.eigenvectorUnitary
  have hO : Oᵀ * O = 1 := Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary
  have hO' : O * Oᵀ = 1 := Unitary.coe_mul_star_self hG.isHermitian.eigenvectorUnitary
  have hs := hG.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  obtain ⟨p,_,hp,Z,hZ,htr⟩ := povm_block_certificate X E hE
  obtain ⟨W,hW,hblock⟩ := average_trace_certificate _ _ Z hZ Q hQ c hc hcJ
  rw [huniform p hp] at hblock
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have ht := trace_bound_uniform_block G W O hG.isHermitian.eigenvalues _
    (inv_pos.mpr hn) hO hO' hs hblock
  rw [hW,htr,← gram_sqrt_trace hG] at ht
  have hnum : 0 ≤ successNumerator X E := by
    exact Finset.sum_nonneg fun i _ => hE.2.1 i (X.col i)
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg (successNumerator X E)) ht 2
  rw [Real.sq_sqrt hnum, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hn.le)] at hh
  change successNumerator X E / (Fintype.card I : ℝ) ≤
      ((CFC.sqrt G).trace / (Fintype.card I : ℝ))^2
  rw [div_pow, div_le_div_iff₀ hn (pow_pos hn 2)]
  have hh' := (le_inv_mul_iff₀ hn).mp hh
  nlinarith only [mul_le_mul_of_nonneg_right hh' hn.le]
end TraceRoot

noncomputable def fiveTraceRoot (ε a b : ℝ) : ℝ :=
  (CFC.sqrt (fiveGram ε a b)).trace

def FiveScalarTraceBound (k : ℕ) : Prop :=
  ∀ g : Fin 5 → ℝ, (∀ i, 0 ≤ g i) → (∑ i, g i) = Real.pi →
    fiveTraceRoot (fiveParity k) ((∑ i, fiveGapPowers k g i)/5)
      ((∑ i, fivePairPowers k g i)/5) ≤
    fiveTraceRoot (fiveParity k) (Real.cos (Real.pi/5)^k) (Real.cos (2*(Real.pi/5))^k)

def FrozenFive (k : ℕ) : Prop :=
  ∃ M, FrozenPOVM M ∧ ∀ v : Fin 5 → Fin 2 → ℝ,
    (∀ i, v i 0 ^ 2 + v i 1 ^ 2 = 1) →
      ∀ E, FrozenPOVM E → frozenSuccess k v E ≤ frozenSuccess k polygonFive M

theorem five_square_root_attains (k : ℕ) :
    ∃ M, FrozenPOVM M ∧ frozenSuccess k polygonFive M =
      (fiveTraceRoot (fiveParity k) (Real.cos (Real.pi/5)^k)
        (Real.cos (2*(Real.pi/5))^k) / 5)^2 := by
  let X := signals k polygonFive
  let G := Xᵀ * X
  have hG : G.PosSemidef := posSemidef_conjTranspose_mul_self X
  have he : G = _ := five_regular_gram k
  have hcomm : Commute (fiveShift (fiveParity k) 1) G := by
    rw [he]
    exact five_regular_commute _ (five_parity_sq k) _ _
  have hroot : Commute (fiveShift (fiveParity k) 1) (CFC.sqrt G) := by
    rw [CFC.sqrt_eq_cfc]
    exact (hcomm.symm.cfc_nnreal _).symm
  have hdiag := five_commute_const_diag _ (five_parity_sq k) _ hroot
  let O : Matrix (Fin 5) (Fin 5) ℝ := hG.isHermitian.eigenvectorUnitary
  have hO : Oᵀ * O = 1 := Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary
  have hO' : O * Oᵀ = 1 := Unitary.coe_mul_star_self hG.isHermitian.eigenvectorUnitary
  have hspec := hG.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  obtain ⟨M,hM,hscore,_⟩ := optimal_frozenPOVM_of_diagonalization X O _
    ((CFC.sqrt G).trace / 5) hO hO' hG.eigenvalues_nonneg hspec (by
      rw [← gram_sqrt_spectral hG]
      exact hdiag)
  refine ⟨M,hM,?_⟩
  have he' : (CFC.sqrt G).trace = fiveTraceRoot (fiveParity k)
      (Real.cos (Real.pi/5)^k) (Real.cos (2*(Real.pi/5))^k) := by rw [he, fiveTraceRoot]
  unfold frozenSuccess
  rw [show signals k polygonFive = X from rfl, hscore, he']
  norm_num

end EB93
