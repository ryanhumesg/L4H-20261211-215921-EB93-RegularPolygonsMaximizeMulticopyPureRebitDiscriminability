import FiveOneCopy

open Matrix BigOperators
open scoped MatrixOrder

namespace EB93

/-- A uniform bound via an orthonormal family and positive coordinate weights. -/
theorem weighted_signal_bound_generic {N : ℕ} {n J : Type*} [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J]
    (X : Matrix n (Fin N) ℝ) (E : Fin N → Matrix n n ℝ) (hE : FrozenPOVM E)
    (U : Matrix n J ℝ) (P : Matrix J (Fin N) ℝ) (w : J → ℝ)
    (hX : X=U*P) (hU : Uᵀ*U=1) (hw : ∀ j, 0<w j)
    (hP : ∀ i, (∑ j, P j i ^ 2/w j) ≤ ∑ j,w j) :
    successNumerator X E ≤ (∑ j,w j)^2 := by
  let L := ∑ j,w j
  let Y := U * diagonal w * Uᵀ
  have hL : 0≤L := Finset.sum_nonneg fun j _ => (hw j).le
  have hdual (i : Fin N) : (L • Y - vecMulVec (X.col i) (X.col i)).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · apply IsHermitian.sub
      · have hy := (PosSemidef.diagonal fun j => (hw j).le).mul_mul_conjTranspose_same U
        exact (hy.smul hL).isHermitian
      · exact (posSemidef_vecMulVec_self_star _).isHermitian
    · intro x
      let z := Uᵀ *ᵥ x
      have hxi : X.col i = U *ᵥ P.col i :=
        congrArg (fun M : Matrix n (Fin N) ℝ => M.col i) hX
      have hb (a : J → ℝ) : x ⬝ᵥ (U *ᵥ a) = a ⬝ᵥ z := by
        change x ⬝ᵥ (U *ᵥ a) = a ⬝ᵥ (Uᵀ *ᵥ x)
        rw [dotProduct_mulVec,← mulVec_transpose,dotProduct_comm]
      have hY : x ⬝ᵥ (Y *ᵥ x) = ∑ j, w j * (z j)^2 := by
        dsimp only [Y]
        rw [Matrix.mul_assoc,← mulVec_mulVec,hb,← mulVec_mulVec]
        simp only [dotProduct,mulVec_diagonal]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [z]
        ring
      have hwz : 0 ≤ ∑ j, w j * z j ^ 2 := Finset.sum_nonneg fun j _ =>
        mul_nonneg (hw j).le (sq_nonneg _)
      let a : J → ℝ := fun j => P j i / Real.sqrt (w j)
      let b : J → ℝ := fun j => Real.sqrt (w j) * z j
      have hab (j : J) : a j*b j=P j i*z j := by
        dsimp [a,b]
        have h := (Real.sqrt_pos.2 (hw j)).ne'
        field_simp
      have hasq (j : J) : a j^2=P j i^2/w j := by
        dsimp [a]
        rw [div_pow,Real.sq_sqrt (hw j).le]
      have hbsq (j : J) : b j^2=w j*z j^2 := by
        dsimp [b]
        rw [mul_pow,Real.sq_sqrt (hw j).le]
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
      simp only [hab,hasq,hbsq] at hCS
      have hB := hCS.trans (mul_le_mul_of_nonneg_right (hP i) hwz)
      rw [star_trivial,sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul,hY,
        vecMulVec_mulVec,dotProduct_smul,dotProduct_comm (X.col i) x,hxi,hb]
      change 0 ≤ L*(∑ j,w j*z j^2)-(P.col i ⬝ᵥ z)*(P.col i ⬝ᵥ z)
      exact sub_nonneg.mpr (by simpa only [dotProduct,col_apply,pow_two] using hB)
  have htrace : Y.trace = L := by
    dsimp only [Y]
    rw [trace_mul_comm,← Matrix.mul_assoc,hU,one_mul,trace_diagonal]
  have hmain : successNumerator X E ≤ L*L := by
    obtain ⟨hp,hsum⟩ := (frozenPOVM_iff E).mp hE
    have hpos {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
        0 ≤ (A*B).trace := by
      open scoped MatrixOrder in
      obtain ⟨V,hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
      rw [hV,← trace_mul_cycle,star_eq_conjTranspose]
      exact (hB.mul_mul_conjTranspose_same V).trace_nonneg
    calc
      _ = ∑ i, (E i*vecMulVec (X.col i) (X.col i)).trace := by
        unfold successNumerator
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
        simp only [dotProduct,mulVec,Finset.mul_sum,mul_assoc]
        rfl
      _ ≤ ∑ i, (E i*(L • Y)).trace := Finset.sum_le_sum fun i _ => by
        have h := hpos (hp i) (hdual i)
        rwa [Matrix.mul_sub,trace_sub,sub_nonneg] at h
      _ = _ := by rw [← trace_sum,← Matrix.sum_mul,hsum,one_mul,trace_smul,htrace]; rfl
  change successNumerator X E ≤ L^2
  nlinarith only [hmain]


private theorem sum_word_succ (k : ℕ) (f : (Fin (k+1) → Fin 2) → ℝ) :
    (∑ a, f a) = ∑ b : Fin 2, ∑ a : Fin k → Fin 2, f (Fin.cons b a) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Fin 2)) f]
  exact Fintype.sum_prod_type _

private theorem word_zero (f : (Fin 0 → Fin 2) → ℝ) :
    (∑ a, f a) = f Fin.elim0 := Fintype.sum_unique _

private def countOne (k : ℕ) (a : Fin k → Fin 2) : ℕ := ∑ i, (a i).val

private theorem countOne_cons (k : ℕ) (b : Fin 2) (a : Fin k → Fin 2) :
    countOne (k+1) (Fin.cons b a) = b.val + countOne k a := by
  simp [countOne,Fin.sum_univ_succ]

private theorem countOne_zero (a : Fin 0 → Fin 2) : countOne 0 a=0 := by simp [countOne]

private theorem tensor_by_count (k : ℕ) (v : Fin 2 → ℝ) (a : Fin k → Fin 2) :
    tensorColumn k v a = (v 0)^(k-countOne k a) * (v 1)^(countOne k a) := by
  induction k with
  | zero => simp [countOne,tensorColumn]
  | succ k ih =>
    let b := a 0
    let w : Fin k → Fin 2 := Fin.tail a
    have ha : a = Fin.cons b w := (Fin.cons_self_tail a).symm
    have hw : countOne k w ≤ k := by
      unfold countOne
      have h : (∑ i : Fin k,(w i).val) ≤ ∑ _i : Fin k,(1:ℕ) :=
        Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (w i).isLt
      simpa using h
    rw [ha,countOne_cons]
    have ht : tensorColumn (k+1) v (Fin.cons b w) = v b * tensorColumn k v w := by
      simp [tensorColumn,Fin.prod_univ_succ]
    rw [ht,ih w]
    have hb : ∀ b : Fin 2, b=0 ∨ b=1 := by decide
    rcases hb b with hb' | hb'
    · rw [hb']
      change v 0 * (v 0^(k-countOne k w)*v 1^countOne k w) =
        v 0^(k+1-(0+countOne k w))*v 1^(0+countOne k w)
      rw [zero_add,show k+1-countOne k w=k-countOne k w+1 by omega,pow_succ']
      ring
    · rw [hb']
      change v 1 * (v 0^(k-countOne k w)*v 1^countOne k w) =
        v 0^(k+1-(1+countOne k w))*v 1^(1+countOne k w)
      rw [show k+1-(1+countOne k w)=k-countOne k w by omega,
        show 1+countOne k w=countOne k w+1 by omega,pow_succ]
      ring

private theorem countOne_le (k : ℕ) (a : Fin k → Fin 2) : countOne k a ≤ k := by
  have h : (∑ i : Fin k,(a i).val) ≤ ∑ _i : Fin k,(1:ℕ) :=
    Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (a i).isLt
  simpa [countOne] using h

private theorem count_case_two (d : ℕ) (hd : d ≤ 2) : d=0 ∨ d=1 ∨ d=2 := by omega
private theorem count_case_three (d : ℕ) (hd : d ≤ 3) : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega


private noncomputable def rowsTwo (n : ℕ) : Fin 3 → ℝ :=
  let t := (Real.sqrt 2)/2
  if n=0 then ![t,t,0] else if n=1 then ![0,0,t] else ![t,-t,0]

private noncomputable def rowsThree (n : ℕ) : Fin 4 → ℝ :=
  let t := Real.sqrt 3 / 6
  if n=0 then ![1/2,0,3*t,0] else if n=1 then ![0,1/2,0,t]
    else if n=2 then ![-1/2,0,t,0] else ![0,-1/2,0,3*t]

private def countBasis {k J : ℕ} (row : ℕ → Fin J → ℝ) :
    Matrix (Fin k → Fin 2) (Fin J) ℝ := Matrix.of fun a j => row (countOne k a) j

private theorem basisTwo : (countBasis (k:=2) rowsTwo)ᵀ * countBasis (k:=2) rowsTwo = 1 := by
  have hs : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,countBasis,Matrix.of_apply]
  simp only [sum_word_succ,countOne_cons,countOne_zero,add_zero,Fin.sum_univ_two,word_zero]
  fin_cases i <;> fin_cases j <;> norm_num [rowsTwo,Matrix.one_apply] <;> ring_nf
  all_goals rw [hs]
  all_goals norm_num

private theorem basisThree : (countBasis (k:=3) rowsThree)ᵀ * countBasis (k:=3) rowsThree = 1 := by
  have hs : Real.sqrt 3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,countBasis,Matrix.of_apply]
  simp only [sum_word_succ,countOne_cons,countOne_zero,add_zero,Fin.sum_univ_two,word_zero]
  fin_cases i <;> fin_cases j <;> norm_num [rowsThree,Matrix.one_apply] <;> ring_nf
  all_goals rw [hs]
  all_goals norm_num

private noncomputable def twoCoords (v : Fin 5 → Fin 2 → ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of fun j i =>
    let x := v i 0
    let y := v i 1
    let t := Real.sqrt 2 / 2
    (![t,t*(x^2-y^2),2*t*x*y] : Fin 3 → ℝ) j

private theorem two_coordinates (v : Fin 5 → Fin 2 → ℝ)
    (hv : ∀ i, v i 0^2+v i 1^2=1) :
    signals 2 v = countBasis rowsTwo * twoCoords v := by
  ext a j
  simp only [Matrix.mul_apply,countBasis,twoCoords,Matrix.of_apply]
  rw [tensor_by_count]
  have hm := countOne_le 2 a
  rcases count_case_two _ hm with h | h | h <;>
    norm_num [h,rowsTwo,Fin.sum_univ_succ] <;> ring_nf
  all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  all_goals nlinarith only [hv j]

private noncomputable def threeCoords (v : Fin 5 → Fin 2 → ℝ) : Matrix (Fin 4) (Fin 5) ℝ :=
  Matrix.of fun j i =>
    let x := v i 0
    let y := v i 1
    let t := Real.sqrt 3 / 2
    (![(x^3-3*x*y^2)/2,(3*x^2*y-y^3)/2,t*x,t*y] : Fin 4 → ℝ) j

private theorem three_coordinates (v : Fin 5 → Fin 2 → ℝ)
    (hv : ∀ i, v i 0^2+v i 1^2=1) :
    signals 3 v = countBasis rowsThree * threeCoords v := by
  ext a j
  simp only [Matrix.mul_apply,countBasis,threeCoords,Matrix.of_apply]
  rw [tensor_by_count]
  have hm := countOne_le 3 a
  rcases count_case_three _ hm with h | h | h | h <;>
    norm_num [h,rowsThree,Fin.sum_univ_succ] <;> ring_nf
  all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  · linear_combination (norm := ring) (3*v j 0 / 4) * hv j
  · linear_combination (norm := ring) (v j 1 / 4) * hv j
  · linear_combination (norm := ring) (v j 0 / 4) * hv j
  · linear_combination (norm := ring) (3*v j 1 / 4) * hv j


theorem five_second_copy_upper (v : Fin 5 → Fin 2 → ℝ)
    (hv : ∀ i, v i 0^2+v i 1^2=1)
    (E : Fin 5 → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ) (hE : FrozenPOVM E) :
    frozenSuccess 2 v E ≤ ((Real.sqrt 2/2+1)^2)/5 := by
  let t := Real.sqrt 2 / 2
  have ht : t^2=1/2 := by dsimp [t]; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have h := weighted_signal_bound_generic (signals 2 v) E hE (countBasis rowsTwo)
    (twoCoords v) (![t,1/2,1/2] : Fin 3 → ℝ)
    (two_coordinates v hv) basisTwo (by
      intro j
      fin_cases j
      all_goals simp
      all_goals positivity) (by
      intro i
      have hq : (v i 0 ^ 2 - v i 1 ^ 2)^2 + (2*v i 0*v i 1)^2=1 := by
        calc
          _ = (v i 0^2+v i 1^2)^2 := by ring
          _ = _ := by rw [hv]; norm_num
      norm_num [twoCoords,Fin.sum_univ_succ,← show t=Real.sqrt 2/2 from rfl]
      rw [mul_pow,mul_pow,mul_pow,ht]
      have htin : t^2/t=t := by rw [pow_two,mul_div_cancel_right₀ _ (by dsimp [t]; positivity)]
      have hrel : ((1/2:ℝ)/t)=t := ht ▸ htin
      rw [hrel]
      have htwo : (2*t)^2=2 := by nlinarith only [ht]
      rw [htwo]
      nlinarith only [hq])
  have hu := div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 5)
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, Finset.sum_empty] at hu
  change frozenSuccess 2 v E ≤ _ at hu
  dsimp [t] at hu
  convert hu using 1
  ring


theorem five_third_copy_upper (v : Fin 5 → Fin 2 → ℝ)
    (hv : ∀ i, v i 0^2+v i 1^2=1)
    (E : Fin 5 → Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ) (hE : FrozenPOVM E) :
    frozenSuccess 3 v E ≤ ((Real.sqrt 2/2+Real.sqrt 6/2)^2)/5 := by
  let a := Real.sqrt 2 / 4
  let b := Real.sqrt 6 / 4
  have ha : a^2=1/8 := by dsimp [a]; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hb : b^2=3/8 := by dsimp [b]; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
  have ha' : 0<a := by dsimp [a]; positivity
  have hb' : 0<b := by dsimp [b]; positivity
  have h := weighted_signal_bound_generic (signals 3 v) E hE (countBasis rowsThree) (threeCoords v)
    (![a,a,b,b] : Fin 4 → ℝ) (three_coordinates v hv) basisThree
    (by intro j; fin_cases j <;> simp [ha',hb']) (by
      intro i
      have h1 : (v i 0^3-3*v i 0*v i 1^2)^2+(3*v i 0^2*v i 1-v i 1^3)^2=1 := by
        calc
          _ = (v i 0^2+v i 1^2)^3 := by ring
          _ = _ := by rw [hv]; norm_num
      norm_num [threeCoords,Fin.sum_univ_succ]
      have hsum : ((v i 0^3-3*v i 0*v i 1^2)/2)^2 +
          ((3*v i 0^2*v i 1-v i 1^3)/2)^2 = 1/4 := by
        simp only [div_pow]
        nlinarith only [h1]
      have hsum' : (Real.sqrt 3 / 2 * v i 0)^2 + (Real.sqrt 3 / 2 * v i 1)^2=3/4 := by
        simp only [mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
        nlinarith only [hv i]
      have hfirst : ((1/4:ℝ)/a)=2*a := (div_eq_iff ha'.ne').2 (by nlinarith only [ha])
      have hsecond : ((3/4:ℝ)/b)=2*b := (div_eq_iff hb'.ne').2 (by nlinarith only [hb])
      calc
        _ = (1/4)/a + (3/4)/b := by rw [← hsum,← hsum']; ring
        _ ≤ _ := by rw [hfirst,hsecond]; nlinarith only [])
  have hu := div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 5)
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, Finset.sum_empty] at hu
  change frozenSuccess 3 v E ≤ _ at hu
  dsimp [a,b] at hu
  convert hu using 1
  ring

end EB93
