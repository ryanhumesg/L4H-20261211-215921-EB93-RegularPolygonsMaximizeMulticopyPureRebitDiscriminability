import FiveGapEndpoint

open Matrix BigOperators

namespace EB93

def fiveSym (d a b : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![d,a,b,b,a; a,d,a,b,b; b,a,d,a,b; b,b,a,d,a; a,b,b,a,d]

theorem fiveSym_product (d a b e x y : ℝ) :
    fiveSym d a b * fiveSym e x y =
    fiveSym (d*e+2*a*x+2*b*y) (d*x+a*e+b*x+b*y+a*y) (d*y+b*e+a*x+b*x+a*y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [fiveSym, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem fiveSym_add (d a b e x y : ℝ) :
    fiveSym d a b + fiveSym e x y = fiveSym (d+e) (a+x) (b+y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem fiveSym_smul (s d a b : ℝ) :
    s • fiveSym d a b = fiveSym (s*d) (s*a) (s*b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem fiveSym_selfAdjoint (d a b : ℝ) : (fiveSym d a b)ᵀ = fiveSym d a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem fiveSym_trace (d a b : ℝ) : (fiveSym d a b).trace = 5*d := by
  simp [Matrix.trace, Matrix.diag, fiveSym, Fin.sum_univ_succ]
  ring

noncomputable def pentagonCos : ℝ := Real.cos (Real.pi/5)
noncomputable def pentagonCosTwo : ℝ := Real.cos (2*(Real.pi/5))

theorem pentagonCos_eq : pentagonCos = (1+Real.sqrt 5)/4 := Real.cos_pi_div_five

theorem pentagonCosTwo_eq : pentagonCosTwo = (Real.sqrt 5-1)/4 := by
  rw [pentagonCosTwo, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private noncomputable def evenP0 : Matrix (Fin 5) (Fin 5) ℝ := fiveSym (1/5) (1/5) (1/5)
private noncomputable def evenP1 : Matrix (Fin 5) (Fin 5) ℝ :=
  fiveSym (2/5) (2/5*pentagonCosTwo) (-(2/5*pentagonCos))
private noncomputable def evenP2 : Matrix (Fin 5) (Fin 5) ℝ :=
  fiveSym (2/5) (-(2/5*pentagonCos)) (2/5*pentagonCosTwo)

private theorem evenP0_idem : evenP0 * evenP0 = evenP0 := by
  rw [evenP0, fiveSym_product]
  norm_num

private theorem evenP1_idem : evenP1 * evenP1 = evenP1 := by
  rw [evenP1, fiveSym_product, pentagonCos_eq, pentagonCosTwo_eq]
  congr 1 <;> nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private theorem evenP2_idem : evenP2 * evenP2 = evenP2 := by
  rw [evenP2, fiveSym_product, pentagonCos_eq, pentagonCosTwo_eq]
  congr 1 <;> nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private theorem evenP01 : evenP0 * evenP1 = 0 := by
  rw [evenP0, evenP1, fiveSym_product, pentagonCos_eq, pentagonCosTwo_eq]
  have h : fiveSym 0 0 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← h]
  congr 1 <;> ring

private theorem evenP02 : evenP0 * evenP2 = 0 := by
  rw [evenP0, evenP2, fiveSym_product, pentagonCos_eq, pentagonCosTwo_eq]
  have h : fiveSym 0 0 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← h]
  congr 1 <;> ring

private theorem evenP12 : evenP1 * evenP2 = 0 := by
  rw [evenP1, evenP2, fiveSym_product, pentagonCos_eq, pentagonCosTwo_eq]
  have h : fiveSym 0 0 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← h]
  congr 1 <;> nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private theorem five_even_psd_and_trace (a b : ℝ)
    (h0 : 0 ≤ 1+2*a+2*b) (h1 : 0 ≤ 1+2*pentagonCosTwo*a-2*pentagonCos*b)
    (h2 : 0 ≤ 1-2*pentagonCos*a+2*pentagonCosTwo*b) :
    (fiveGram 1 a b).PosSemidef ∧ fiveTraceRoot 1 a b = Real.sqrt (1+2*a+2*b) +
      2*Real.sqrt (1+2*pentagonCosTwo*a-2*pentagonCos*b) +
      2*Real.sqrt (1-2*pentagonCos*a+2*pentagonCosTwo*b) := by
  let e0 := 1+2*a+2*b
  let e1 := 1+2*pentagonCosTwo*a-2*pentagonCos*b
  let e2 := 1-2*pentagonCos*a+2*pentagonCosTwo*b
  let r0 := Real.sqrt e0
  let r1 := Real.sqrt e1
  let r2 := Real.sqrt e2
  let S := r0 • evenP0 + r1 • evenP1 + r2 • evenP2
  have hP0 : evenP0ᵀ = evenP0 := fiveSym_selfAdjoint ..
  have hP1 : evenP1ᵀ = evenP1 := fiveSym_selfAdjoint ..
  have hP2 : evenP2ᵀ = evenP2 := fiveSym_selfAdjoint ..
  have h01 : evenP1 * evenP0 = 0 := by
    have h := congrArg Matrix.transpose evenP01
    rwa [transpose_mul, hP1, hP0, transpose_zero] at h
  have h02 : evenP2 * evenP0 = 0 := by
    have h := congrArg Matrix.transpose evenP02
    rwa [transpose_mul, hP2, hP0, transpose_zero] at h
  have h12 : evenP2 * evenP1 = 0 := by
    have h := congrArg Matrix.transpose evenP12
    rwa [transpose_mul, hP2, hP1, transpose_zero] at h
  have hbase : e0 • evenP0 + e1 • evenP1 + e2 • evenP2 = fiveSym 1 a b := by
    simp only [evenP0, evenP1, evenP2, fiveSym_smul, fiveSym_add, e0, e1, e2]
    rw [pentagonCos_eq, pentagonCosTwo_eq]
    congr 1 <;>
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),
        congrArg (fun z : ℝ => a*z) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)),
        congrArg (fun z : ℝ => b*z) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5))]
  have hS : S * S = fiveGram 1 a b := by
    have hEq : fiveGram 1 a b = fiveSym 1 a b := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [fiveGram, fiveSym]
    rw [hEq]
    rw [← hbase]
    simp only [S, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      evenP0_idem, evenP1_idem, evenP2_idem, evenP01, evenP02, evenP12, h01, h02, h12,
      smul_zero, add_zero, zero_add, smul_smul,
      show r0*r0 = e0 from Real.mul_self_sqrt h0, show r1*r1 = e1 from Real.mul_self_sqrt h1,
      show r2*r2 = e2 from Real.mul_self_sqrt h2]
  have hpos (P : Matrix (Fin 5) (Fin 5) ℝ) (hT : Pᵀ = P) (hPP : P * P = P) :
      P.PosSemidef := by
    have he : Pᴴ * P = P := by rw [conjTranspose_eq_transpose_of_trivial, hT, hPP]
    rw [← he]
    exact posSemidef_conjTranspose_mul_self P
  have hSpos : S.PosSemidef :=
    (((hpos evenP0 hP0 evenP0_idem).smul (Real.sqrt_nonneg e0)).add
      ((hpos evenP1 hP1 evenP1_idem).smul (Real.sqrt_nonneg e1))).add
      ((hpos evenP2 hP2 evenP2_idem).smul (Real.sqrt_nonneg e2))
  have hSQ := posSemidef_conjTranspose_mul_self S
  rw [hSpos.isHermitian.eq, hS] at hSQ
  refine ⟨hSQ, ?_⟩
  open scoped MatrixOrder in
  have hroot := CFC.sqrt_unique hS hSpos.nonneg
  rw [fiveTraceRoot, hroot]
  simp only [S, trace_add, trace_smul, evenP0, evenP1, evenP2, fiveSym_trace]
  change r0 * (5*(1/5)) + r1 * (5*(2/5)) + r2 * (5*(2/5)) = _
  ring

theorem five_even_psd (a b : ℝ)
    (h0 : 0 ≤ 1+2*a+2*b) (h1 : 0 ≤ 1+2*pentagonCosTwo*a-2*pentagonCos*b)
    (h2 : 0 ≤ 1-2*pentagonCos*a+2*pentagonCosTwo*b) :
    (fiveGram 1 a b).PosSemidef := (five_even_psd_and_trace a b h0 h1 h2).1

theorem five_even_sqrt_trace (a b : ℝ)
    (h0 : 0 ≤ 1+2*a+2*b) (h1 : 0 ≤ 1+2*pentagonCosTwo*a-2*pentagonCos*b)
    (h2 : 0 ≤ 1-2*pentagonCos*a+2*pentagonCosTwo*b) :
    fiveTraceRoot 1 a b = Real.sqrt (1+2*a+2*b) +
      2*Real.sqrt (1+2*pentagonCosTwo*a-2*pentagonCos*b) +
      2*Real.sqrt (1-2*pentagonCos*a+2*pentagonCosTwo*b) :=
  (five_even_psd_and_trace a b h0 h1 h2).2

end EB93
