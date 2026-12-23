import FiveSmall

open Matrix BigOperators

namespace EB93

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

private noncomputable def u (n : ℕ) : Fin 5 → ℝ :=
  let a := Real.sqrt 6/4
  let b := Real.sqrt 2/2
  let c := Real.sqrt 2/4
  if n=0 then ![a,b,0,c,0]
  else if n=1 then ![0,0,b/2,0,c]
  else if n=2 then ![a/3,0,0,-c,0]
  else if n=3 then ![0,0,b/2,0,-c]
  else ![a,-b,0,c,0]

private noncomputable def U : Matrix (Fin 4 → Fin 2) (Fin 5) ℝ :=
  Matrix.of fun z i => u (countOne 4 z) i

private theorem orthogonal : Uᵀ * U = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = (6:ℝ) := Real.sq_sqrt (by norm_num)
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply]
  simp only [sum_word_succ, countOne_cons, countOne_zero, add_zero, Fin.sum_univ_two, word_zero]
  fin_cases i <;> fin_cases j <;> norm_num [u, Matrix.one_apply] <;> ring_nf
  all_goals first | rw [h2] | rw [h6]
  all_goals norm_num

private noncomputable def coords (v : Fin 5 → Fin 2 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun j i =>
    let x := v i 0
    let y := v i 1
    let a := Real.sqrt 6/4
    let b := Real.sqrt 2/2
    let c := Real.sqrt 2/4
    (![a,b*(x^2-y^2),b*(2*x*y),c*(x^4-6*x^2*y^2+y^4),
      c*(4*x*y*(x^2-y^2))] : Fin 5 → ℝ) j

private theorem coordinates (v : Fin 5 → Fin 2 → ℝ)
    (hv : ∀ i, v i 0^2+v i 1^2=1) : signals 4 v = U * coords v := by
  ext z i
  simp only [Matrix.mul_apply, U, coords, Matrix.of_apply]
  rw [tensor_by_count]
  have hm := countOne_le 4 z
  have hcases : countOne 4 z=0 ∨ countOne 4 z=1 ∨ countOne 4 z=2 ∨
      countOne 4 z=3 ∨ countOne 4 z=4 := by omega
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have h6 := Real.sq_sqrt (by norm_num : (0:ℝ)≤6)
  have hq := congrArg (fun a : ℝ => a^2) (hv i)
  rcases hcases with h | h | h | h | h <;>
    norm_num [h,u,Fin.sum_univ_succ] <;> ring_nf <;>
    simp only [h2,h6]
  all_goals nlinarith only [hv i, hq, congrArg (fun r : ℝ => (v i 0)^2*r) (hv i),
    congrArg (fun r : ℝ => (v i 1)^2*r) (hv i),
    congrArg (fun r : ℝ => (v i 0*v i 1)*r) (hv i)]

theorem five_fourth_copy_sharp_upper (v : Fin 5 → Fin 2 → ℝ)
    (hv : ∀ i, v i 0^2+v i 1^2=1)
    (E : Fin 5 → Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℝ) (hE : FrozenPOVM E) :
    frozenSuccess 4 v E ≤ ((Real.sqrt 6/4+3/2)^2)/5 := by
  let a := Real.sqrt 6/4
  let b := Real.sqrt 2/2
  let c := Real.sqrt 2/4
  have ha : 0<a := by dsimp [a]; positivity
  have h := weighted_signal_bound_generic (signals 4 v) E hE U (coords v)
    (![a,1/2,1/2,1/4,1/4] : Fin 5 → ℝ) (coordinates v hv) orthogonal
    (by intro j; fin_cases j <;> norm_num [ha]) (by
      intro i
      let x := v i 0
      let y := v i 1
      have hxy : x^2+y^2=1 := hv i
      have htrig2 : (x^2-y^2)^2+(2*x*y)^2=1 := by
        calc _ = (x^2+y^2)^2 := by ring
             _ = _ := by rw [hxy]; norm_num
      have htrig4 : (x^4-6*x^2*y^2+y^4)^2+(4*x*y*(x^2-y^2))^2=1 := by
        calc _ = (x^2+y^2)^4 := by ring
             _ = _ := by rw [hxy]; norm_num
      simp only [coords, Matrix.of_apply, Fin.sum_univ_succ, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.sum_empty]
      change a^2/a + ((b*(x^2-y^2))^2/(1/2) + ((b*(2*x*y))^2/(1/2) +
        ((c*(x^4-6*x^2*y^2+y^4))^2/(1/4) + ((c*(4*x*y*(x^2-y^2)))^2/(1/4) + 0)))) ≤
        a + (1/2 + (1/2 + (1/4 + (1/4 + 0))))
      rw [sq, mul_div_cancel_left₀ _ ha.ne']
      simp only [mul_pow, show b^2 = 1/2 by
        dsimp [b]; rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; norm_num,
        show c^2 = 1/8 by
          dsimp [c]; rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; norm_num]
      linarith only [htrig2,htrig4])
  have hu := div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 5)
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, Finset.sum_empty] at hu
  change frozenSuccess 4 v E ≤ _ at hu
  dsimp [a,b,c] at hu
  convert hu using 1
  ring

end EB93
