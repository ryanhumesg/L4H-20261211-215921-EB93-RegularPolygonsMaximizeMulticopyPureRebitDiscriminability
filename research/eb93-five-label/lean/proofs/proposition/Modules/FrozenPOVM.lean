import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

open Matrix BigOperators

namespace EB93

/-- The literal measurement predicate in the admitted target. -/
def FrozenPOVM {n I : Type*} [Fintype n] [Fintype I] [DecidableEq n] (M : I → Matrix n n ℝ) : Prop :=
  (∀ i a b, M i a b = M i b a) ∧
  (∀ i (x : n → ℝ), 0 ≤ ∑ a, ∑ b, x a * M i a b * x b) ∧
  ∀ a b, ∑ i, M i a b = if a = b then 1 else 0

/-- The literal success numerator, with an arbitrary family of signal columns. -/
def successNumerator {n I : Type*} [Fintype n] [Fintype I] (X : Matrix n I ℝ)
    (M : I → Matrix n n ℝ) : ℝ :=
  ∑ i, ∑ a, ∑ b, X a i * M i a b * X b i

def tensorColumn (k : ℕ) (v : Fin 2 → ℝ) (a : Fin k → Fin 2) : ℝ :=
  ∏ t : Fin k, v (a t)

abbrev signals {N : ℕ} (k : ℕ) (v : Fin N → Fin 2 → ℝ) :
    Matrix (Fin k → Fin 2) (Fin N) ℝ :=
  Matrix.of fun a i => tensorColumn k (v i) a

/-- The success expression in the admitted target. -/
noncomputable def frozenSuccess {N : ℕ} (k : ℕ) (v : Fin N → Fin 2 → ℝ)
    (M : Fin N → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℝ) : ℝ :=
  successNumerator (signals k v) M / N

section Finite

variable {n I : Type*} [Fintype n] [Fintype I] [DecidableEq n] [DecidableEq I]

omit [DecidableEq I] in
theorem frozenPOVM_iff (M : I → Matrix n n ℝ) :
    FrozenPOVM M ↔ (∀ i, (M i).PosSemidef) ∧ ∑ i, M i = 1 := by
  unfold FrozenPOVM
  simp only [posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian,
    star_trivial, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  constructor
  · rintro ⟨hs, hp, hsum⟩
    refine ⟨fun i => ⟨by ext a b; simpa using (hs i a b).symm, hp i⟩, ?_⟩
    ext a b
    simpa only [Matrix.sum_apply, one_apply] using hsum a b
  · rintro ⟨hp, hsum⟩
    refine ⟨fun i a b => by
      simpa using (congrArg (fun A : Matrix n n ℝ => A a b) (hp i).1).symm,
      fun i => (hp i).2, ?_⟩
    intro a b
    simpa only [Matrix.sum_apply, one_apply] using congrFun (congrFun hsum a) b

omit [Fintype n] [DecidableEq n] [DecidableEq I] in
private theorem column_outer_sum (U : Matrix n I ℝ) :
    ∑ i, vecMulVec (U.col i) (U.col i) = U * Uᵀ := by
  ext a b
  simp [Matrix.sum_apply, mul_apply, vecMulVec_apply]

omit [DecidableEq n] in
private theorem column_trace (v : n → ℝ) (E : Matrix n n ℝ) :
    (E * vecMulVec v v).trace = ∑ a, ∑ b, v a * E a b * v b := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

private theorem trace_mul_nonneg {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  open scoped MatrixOrder in
  obtain ⟨V, hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hV, ← trace_mul_cycle, star_eq_conjTranspose]
  exact (hB.mul_mul_conjTranspose_same V).trace_nonneg

omit [Fintype I] [DecidableEq n] [DecidableEq I] in
private theorem scalar_column (U : Matrix n I ℝ) (i : I) (v : n → ℝ) :
    U.col i ⬝ᵥ v = (Uᵀ *ᵥ v) i := rfl

omit [DecidableEq I] in
/-- A Gram factor with a uniform diagonal gives an exact optimality certificate.
The contraction hypothesis permits zero eigenvalues and repeated signals. -/
theorem optimal_frozenPOVM_of_gram_factor [Nonempty I] (X U : Matrix n I ℝ)
    (S : Matrix I I ℝ) (d : ℝ)
    (hX : X = U * (Sᵀ * S)) (hX' : Uᵀ * X = Sᵀ * S)
    (hP : (1 - U * Uᵀ).PosSemidef) (hdiag : ∀ i, (Sᵀ * S) i i = d) :
    ∃ M, FrozenPOVM M ∧ successNumerator X M = (Fintype.card I : ℝ) * d^2 ∧
      ∀ E, FrozenPOVM E → successNumerator X E ≤ successNumerator X M := by
  let c : ℝ := (Fintype.card I : ℝ)⁻¹
  let P : Matrix n n ℝ := 1 - U * Uᵀ
  let B := Sᵀ * S
  let V := U * Sᵀ
  let M : I → Matrix n n ℝ := fun i => vecMulVec (U.col i) (U.col i) + c • P
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hM : FrozenPOVM M := by
    apply (frozenPOVM_iff M).2
    refine ⟨fun i => ?_, ?_⟩
    · exact (by simpa using posSemidef_vecMulVec_self_star (U.col i) :
        (vecMulVec (U.col i) (U.col i)).PosSemidef).add (hP.smul hc)
    · dsimp only [M]
      rw [Finset.sum_add_distrib, column_outer_sum, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hcard, one_smul]
      exact add_sub_cancel _ _
  have hcol (i : I) : Uᵀ *ᵥ X.col i = B.col i := by
    exact congrArg (fun A : Matrix I I ℝ => A.col i) hX'
  have hPr (i : I) : P *ᵥ X.col i = 0 := by
    rw [show P = 1 - U * Uᵀ from rfl, sub_mulVec, one_mulVec, ← mulVec_mulVec, hcol i]
    exact sub_eq_zero.mpr (congrArg (fun A : Matrix n I ℝ => A.col i) hX)
  have hScore : successNumerator X M = (Fintype.card I : ℝ) * d^2 := by
    unfold successNumerator
    calc
      _ = ∑ i : I, d^2 := Finset.sum_congr rfl fun i _ => by
        change (∑ a, ∑ b, X.col i a * M i a b * X.col i b) = d^2
        rw [← column_trace, mul_vecMulVec, trace_vecMulVec]
        have hsplit : M i *ᵥ X.col i = d • U.col i := by
          dsimp only [M]
          rw [add_mulVec, smul_mulVec, hPr, smul_zero, add_zero, vecMulVec_mulVec,
            scalar_column, hcol]
          rw [show B.col i i = d from hdiag i]
          ext j
          simp [smul_eq_mul, mul_comm]
        rw [hsplit, smul_dotProduct, dotProduct_comm (U.col i), dotProduct_comm,
          scalar_column, hcol]
        simp [hdiag i, B, pow_two]
      _ = _ := by simp
  refine ⟨M, hM, hScore, fun E hE => ?_⟩
  let Y : Matrix n n ℝ := d • (V * Vᵀ)
  have hdual (i : I) : (Y - vecMulVec (X.col i) (X.col i)).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · apply IsHermitian.sub
      · simpa [Y, conjTranspose_eq_transpose_of_trivial] using
          (posSemidef_self_mul_conjTranspose V).isHermitian.smul (IsSelfAdjoint.all d)
      · simpa using (posSemidef_vecMulVec_self_star (X.col i)).isHermitian
    · intro z
      have hXi : X.col i = V *ᵥ S.col i := by
        have hh := hX
        rw [← Matrix.mul_assoc] at hh
        exact congrArg (fun A : Matrix n I ℝ => A.col i) hh
      have hCS : (S.col i ⬝ᵥ (Vᵀ *ᵥ z))^2 ≤ (S.col i ⬝ᵥ S.col i) *
          ((Vᵀ *ᵥ z) ⬝ᵥ (Vᵀ *ᵥ z)) := by
        simpa only [dotProduct, pow_two] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (S.col i) (Vᵀ *ᵥ z)
      have hh : S.col i ⬝ᵥ S.col i = d := hdiag i
      rw [hh] at hCS
      have hbil (w : I → ℝ) : z ⬝ᵥ (V *ᵥ w) = w ⬝ᵥ (Vᵀ *ᵥ z) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      rw [star_trivial, sub_mulVec, dotProduct_sub, show Y = d • (V * Vᵀ) from rfl,
        smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, hbil,
        vecMulVec_mulVec, dotProduct_smul, hXi, dotProduct_comm (V *ᵥ S.col i) z, hbil]
      change 0 ≤ d * _ - _ * _
      exact sub_nonneg.mpr (by simpa only [pow_two, MulOpposite.unop_op] using hCS)
  rw [hScore]
  have htrace : Y.trace = (Fintype.card I : ℝ) * d^2 := by
    have hUU : Uᵀ * (U * B) = B := by rwa [← hX]
    have htr : (V * Vᵀ).trace = B.trace := by
      dsimp only [V]
      rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc U,
        trace_mul_comm]
      exact congrArg Matrix.trace hUU
    rw [show Y = d • (V * Vᵀ) from rfl, trace_smul, htr]
    simp [Matrix.trace, Matrix.diag, B, hdiag, smul_eq_mul, pow_two, mul_left_comm]
  calc
    successNumerator X E = ∑ i, (E i * vecMulVec (X.col i) (X.col i)).trace :=
      Finset.sum_congr rfl fun i _ => (column_trace _ _).symm
    _ ≤ ∑ i, (E i * Y).trace := Finset.sum_le_sum fun i _ => by
      have hh := trace_mul_nonneg (((frozenPOVM_iff E).mp hE).1 i) (hdual i)
      rwa [Matrix.mul_sub, trace_sub, sub_nonneg] at hh
    _ = _ := by rw [← trace_sum, ← Matrix.sum_mul, ((frozenPOVM_iff E).mp hE).2, one_mul, htrace]

end Finite

end EB93
