import GramAverage
import AngleSorting

open Matrix BigOperators

namespace EB93

def fiveShift (ε : ℝ) : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ :=
  ![1,
    !![0,0,0,0,ε; 1,0,0,0,0; 0,1,0,0,0; 0,0,1,0,0; 0,0,0,1,0],
    !![0,0,0,ε,0; 0,0,0,0,ε; 1,0,0,0,0; 0,1,0,0,0; 0,0,1,0,0],
    !![0,0,ε,0,0; 0,0,0,ε,0; 0,0,0,0,ε; 1,0,0,0,0; 0,1,0,0,0],
    !![0,ε,0,0,0; 0,0,ε,0,0; 0,0,0,ε,0; 0,0,0,0,ε; 1,0,0,0,0]]

def fiveGram (ε a b : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1,a,b,ε*b,ε*a; a,1,a,b,ε*b; b,a,1,a,b;
    ε*b,b,a,1,a; ε*a,ε*b,b,a,1]

def fiveAngleGram (ε a b : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1,a 0,b 0,ε 3*b 3,ε 4*a 4; a 0,1,a 1,b 1,ε 4*b 4;
    b 0,a 1,1,a 2,b 2; ε 3*b 3,b 1,a 2,1,a 3;
    ε 4*a 4,ε 4*b 4,b 2,a 3,1]

theorem five_shift_orthogonal (ε : ℝ) (he : ε^2 = 1) (j : Fin 5) :
    (fiveShift ε j)ᵀ * fiveShift ε j = 1 := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [fiveShift, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, ← pow_two, he]

theorem five_shift_diagonal (ε : ℝ) (he : ε^2 = 1) (p : Fin 5 → ℝ) (hp : ∑ j,p j = 1) :
    (1/5 : ℝ) • (∑ j, fiveShift ε j * diagonal p * (fiveShift ε j)ᵀ) =
      (1/5 : ℝ) • 1 := by
  ext a b
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.diagonal_apply]
  fin_cases a <;> fin_cases b <;>
    norm_num [fiveShift, Fin.sum_univ_succ] <;>
    ring_nf <;> try rw [he]
  all_goals norm_num [Fin.sum_univ_succ] at hp
  all_goals linarith only [hp]

theorem five_average_gram (ε : ℝ) (he : ε^2 = 1) (a b : Fin 5 → ℝ) :
    (1/5 : ℝ) • (∑ j, fiveShift ε j * fiveAngleGram (fun _ => ε) a b * (fiveShift ε j)ᵀ) =
      fiveGram ε ((∑ j, a j)/5) ((∑ j, b j)/5) := by
  have he₃ : ε^3 = ε := by rw [pow_succ, he, one_mul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [fiveShift, fiveAngleGram, fiveGram, Fin.sum_univ_succ] <;> ring_nf
  all_goals first | rw [he] | rw [he₃]
  all_goals ring

theorem five_regular_commute (ε : ℝ) (he : ε^2 = 1) (a b : ℝ) :
    Commute (fiveShift ε 1) (fiveGram ε a b) := by
  show fiveShift ε 1 * fiveGram ε a b = fiveGram ε a b * fiveShift ε 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fiveShift, fiveGram, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring_nf
  all_goals rw [he]
  all_goals ring

theorem five_commute_const_diag (ε : ℝ) (he : ε^2 = 1) (A : Matrix (Fin 5) (Fin 5) ℝ)
    (h : Commute (fiveShift ε 1) A) : ∀ i, A i i = A.trace / 5 := by
  have hc : fiveShift ε 1 * A * (fiveShift ε 1)ᵀ = A := by
    rw [h.eq, Matrix.mul_assoc, mul_eq_one_comm.mp (five_shift_orthogonal ε he 1), mul_one]
  have hstep₁ := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 1 1) hc
  have hstep₂ := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 2 2) hc
  have hstep₃ := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 3 3) hc
  have hstep₄ := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 4 4) hc
  norm_num [fiveShift, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at hstep₁ hstep₂ hstep₃ hstep₄
  intro i
  fin_cases i <;> norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_succ] <;> linarith

end EB93
