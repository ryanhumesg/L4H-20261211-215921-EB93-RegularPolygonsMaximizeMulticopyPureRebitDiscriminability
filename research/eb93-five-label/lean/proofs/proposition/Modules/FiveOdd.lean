import FiveCirculant

open Matrix BigOperators
open scoped MatrixOrder

namespace EB93

private def oddSign : Matrix (Fin 5) (Fin 5) ℝ :=
  diagonal ![1, -1, 1, -1, 1]

private theorem oddSign_sq : oddSign * oddSign = 1 := by
  rw [oddSign, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

private theorem oddSign_T : oddSignᵀ = oddSign := diagonal_transpose _

private theorem odd_gram_conj (a b : ℝ) :
    oddSign * fiveGram 1 (-a) b * oddSign = fiveGram (-1) a b := by
  ext i j
  rw [oddSign, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> norm_num [fiveGram]

theorem five_odd_sqrt_trace (a b : ℝ)
    (h0 : 0 ≤ 1-2*a+2*b) (h1 : 0 ≤ 1-2*pentagonCosTwo*a-2*pentagonCos*b)
    (h2 : 0 ≤ 1+2*pentagonCos*a+2*pentagonCosTwo*b) :
    fiveTraceRoot (-1) a b = Real.sqrt (1-2*a+2*b) +
      2*Real.sqrt (1-2*pentagonCosTwo*a-2*pentagonCos*b) +
      2*Real.sqrt (1+2*pentagonCos*a+2*pentagonCosTwo*b) := by
  let G := fiveGram 1 (-a) b
  let S := CFC.sqrt G
  have hG : G.PosSemidef := by
    -- The square-root trace formula alone uses only the nonnegative scalar entries.
    -- The matrix decomposition here certifies positivity of the even Gram form.
    exact five_even_psd (-a) b (by linarith only [h0]) (by linarith only [h1])
      (by linarith only [h2])
  have hS : S * S = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  have hD : (oddSign * S * oddSign).PosSemidef := by
    have h := (CFC.sqrt_nonneg G).posSemidef.mul_mul_conjTranspose_same oddSign
    rwa [conjTranspose_eq_transpose_of_trivial, oddSign_T] at h
  have hsq : (oddSign * S * oddSign) * (oddSign * S * oddSign) = fiveGram (-1) a b := by
    calc
      _ = oddSign * (S * (oddSign * oddSign) * S) * oddSign := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [oddSign_sq, mul_one, hS, odd_gram_conj]
  have hroot := CFC.sqrt_unique hsq hD.nonneg
  rw [fiveTraceRoot, hroot, trace_mul_comm, ← Matrix.mul_assoc, oddSign_sq, one_mul]
  change fiveTraceRoot 1 (-a) b = _
  simpa only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using
    five_even_sqrt_trace (-a) b (by linarith only [h0]) (by linarith only [h1])
      (by linarith only [h2])

end EB93
