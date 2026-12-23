import GramAverage
import AngleSorting
import TwoBasesPhysical

open Matrix BigOperators

namespace EB93

section
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem score_nonnegative (X : Matrix n (Fin 4) ℝ) (E : Fin 4 → Matrix n n ℝ)
    (hE : FrozenPOVM E) : 0 ≤ successNumerator X E := by
  apply Finset.sum_nonneg
  intro i _
  exact hE.2.1 i (X.col i)

/-- Any orthogonal average that makes the weight block uniform bounds all
POVM scores from an explicit spectral decomposition of the averaged Gram matrix. -/
theorem score_le_of_averaged_diagonalization (X : Matrix n (Fin 4) ℝ)
    (E : Fin 4 → Matrix n n ℝ) (hE : FrozenPOVM E)
    (Q : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (hQ : ∀ j, (Q j)ᵀ*Q j=1)
    (huniform : ∀ p : Fin 4 → ℝ, (∑ j,p j)=1 →
      ((1/4 : ℝ) • ∑ j, Q j * diagonal p * (Q j)ᵀ) = (1/4 : ℝ) • 1)
    (O : Matrix (Fin 4) (Fin 4) ℝ) (eigen : Fin 4 → ℝ) (hO : Oᵀ*O=1)
    (hG : (1/4 : ℝ) • (∑ j, Q j*(Xᵀ*X)*(Q j)ᵀ) = O*diagonal eigen*Oᵀ) :
    successNumerator X E / 4 ≤ ((∑ i, Real.sqrt (eigen i))/4)^2 := by
  obtain ⟨p,_,hp,Z,hZ,htr⟩ := povm_block_certificate X E hE
  obtain ⟨W,hW,hblock⟩ := average_trace_certificate _ _ Z hZ Q hQ (1/4)
    (by norm_num) (by norm_num)
  rw [huniform p hp] at hblock
  have h := trace_bound_uniform_block _ W O eigen (1/4) (by norm_num) hO
    (mul_eq_one_comm.mp hO) hG hblock
  have hs : Real.sqrt (1/4 : ℝ) = 1/2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [hW,htr,hs] at h
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (successNumerator X E)) h 2
  rw [Real.sq_sqrt (score_nonnegative X E hE)] at hsq
  linarith only [hsq]

end

/-- Cyclic list of adjacent overlaps and its two opposite overlaps. -/
def angleGramForm (ε a b c d u v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,a,u,ε*d; a,1,b,v; u,b,1,c; ε*d,v,c,1]

def shift (ε : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![1, !![0,0,0,ε; 1,0,0,0; 0,1,0,0; 0,0,1,0],
       !![0,0,ε,0; 0,0,0,ε; 1,0,0,0; 0,1,0,0],
       !![0,ε,0,0; 0,0,ε,0; 0,0,0,ε; 1,0,0,0]]

theorem shift_orthogonal (ε : ℝ) (he : ε^2=1) (j : Fin 4) :
    (shift ε j)ᵀ*shift ε j=1 := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [shift, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, ← pow_two, he]

theorem shift_uniform (ε : ℝ) (he : ε^2=1) (p : Fin 4 → ℝ) (hp : ∑ j, p j=1) :
    (1/4 : ℝ) • (∑ j, shift ε j * diagonal p * (shift ε j)ᵀ) = (1/4 : ℝ) • 1 := by
  ext a b
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.diagonal_apply]
  fin_cases a <;> fin_cases b <;>
    norm_num [shift, Fin.sum_univ_succ] <;>
    ring_nf <;> try rw [he]
  all_goals norm_num [Fin.sum_univ_succ] at hp
  all_goals linarith only [hp]

theorem shift_average_gram (ε a b c d u v : ℝ) (he : ε^2=1) :
    (1/4 : ℝ) • (∑ j, shift ε j * angleGramForm ε a b c d u v * (shift ε j)ᵀ) =
    angleGramForm ε ((a+b+c+d)/4) ((a+b+c+d)/4) ((a+b+c+d)/4) ((a+b+c+d)/4)
      ((1+ε)*(u+v)/4) ((1+ε)*(u+v)/4) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [shift, angleGramForm, Fin.sum_univ_succ] <;> ring_nf
  all_goals rw [he]
  all_goals ring


end EB93
