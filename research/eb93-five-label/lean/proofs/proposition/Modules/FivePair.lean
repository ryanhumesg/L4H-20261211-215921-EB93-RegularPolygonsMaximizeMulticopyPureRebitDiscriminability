import PairBound

open Matrix BigOperators

namespace EB93

private noncomputable def pairBasisFive : Matrix (Fin 5) (Fin 5) ℝ :=
  let t := Real.sqrt 2/2
  !![t,t,0,0,0; t,-t,0,0,0; 0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,1]

private theorem pairBasisFive_orthogonal : pairBasisFive*pairBasisFiveᵀ=1 := by
  have h : (Real.sqrt 2/2)^2=1/2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pairBasisFive, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
      ← pow_two,h]

private theorem pair_upper_five_aux {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n (Fin 5) ℝ) (E : Fin 5 → Matrix n n ℝ) (hE : FrozenPOVM E)
    (hunit : ∀ i, (Xᵀ*X) i i = 1)
    (u : ℝ) (hu : (Xᵀ*X) 0 1 = u) (hu' : (Xᵀ*X) 1 0 = u) (habs : |u|≤1) :
    successNumerator X E / 5 ≤ (4+Real.sqrt (1-u^2))/5 := by
  let G := Xᵀ*X
  obtain ⟨p,hp,hp₁,Z,hZ,htr⟩ := povm_block_certificate X E hE
  let D := diagonal p
  let O := pairBasisFive
  have hb := trace_le_of_block_diagonals G D Z O hZ pairBasisFive_orthogonal
  rw [htr] at hb
  have hG : ∀ i, (Oᵀ*G*O) i i = (![1+u,1-u,1,1,1] : Fin 5 → ℝ) i := by
    have hs : (Real.sqrt 2/2)^2=1/2 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    intro i
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    fin_cases i <;>
      norm_num [O,pairBasisFive,Fin.sum_univ_succ,show ∀ i, G i i=1 from hunit,
        show G 0 1=u from hu,show G 1 0=u from hu'] <;>
      ring_nf
    all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    all_goals ring
  have hD : ∀ i, (Oᵀ*D*O) i i =
      (![(p 0+p 1)/2,(p 0+p 1)/2,p 2,p 3,p 4] : Fin 5 → ℝ) i := by
    intro i
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    fin_cases i <;> norm_num [O,D,pairBasisFive,Fin.sum_univ_succ] <;> ring_nf
    all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    all_goals ring
  simp only [hG,hD,Fin.sum_univ_succ,Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero,one_mul] at hb
  let t := Real.sqrt ((p 0+p 1)/2)
  let r := Real.sqrt (1+u)+Real.sqrt (1-u)
  have h₁ : 0≤1+u := by linarith only [(abs_le.mp habs).1]
  have h₂ : 0≤1-u := by linarith only [(abs_le.mp habs).2]
  rw [Real.sqrt_mul h₁, Real.sqrt_mul h₂] at hb
  have hb' : Real.sqrt (successNumerator X E) ≤
      (r/Real.sqrt 2)*Real.sqrt (p 0+p 1) + Real.sqrt (p 2)+Real.sqrt (p 3)+Real.sqrt (p 4) := by
    dsimp [r]
    have ht : t=Real.sqrt (p 0+p 1)/Real.sqrt 2 :=
      Real.sqrt_div (add_nonneg (hp 0) (hp 1)) _
    change Real.sqrt (successNumerator X E) ≤
      Real.sqrt (1+u)*t+(Real.sqrt (1-u)*t+(Real.sqrt (p 2)+(Real.sqrt (p 3)+Real.sqrt (p 4)))) at hb
    rw [ht] at hb
    convert hb using 1
    ring
  let a : Fin 4 → ℝ := ![r/Real.sqrt 2,1,1,1]
  let b : Fin 4 → ℝ := ![Real.sqrt (p 0+p 1),Real.sqrt (p 2),Real.sqrt (p 3),Real.sqrt (p 4)]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hsum : (∑ j : Fin 4, b j^2)=1 := by
    norm_num [b,Fin.sum_univ_succ,Real.sq_sqrt (add_nonneg (hp 0) (hp 1)),
      Real.sq_sqrt (hp 2),Real.sq_sqrt (hp 3),Real.sq_sqrt (hp 4)]
    simpa [Fin.sum_univ_succ,add_assoc] using hp₁
  rw [hsum,mul_one] at hCS
  have hb'' : Real.sqrt (successNumerator X E)≤∑ j : Fin 4,a j*b j := by
    simpa [a,b,Fin.sum_univ_succ,add_assoc] using hb'
  have hh := (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb'' 2).trans hCS
  rw [Real.sq_sqrt (show 0 ≤ successNumerator X E from
    Finset.sum_nonneg fun i _ => hE.2.1 i (X.col i))] at hh
  have hrs : r^2=2+2*Real.sqrt (1-u^2) := by
    have hm : Real.sqrt (1+u)*Real.sqrt (1-u)=Real.sqrt (1-u^2) := by
      rw [← Real.sqrt_mul h₁,show (1+u)*(1-u)=1-u^2 by ring]
    dsimp [r]
    nlinarith only [Real.sq_sqrt h₁,Real.sq_sqrt h₂,hm]
  norm_num [a,Fin.sum_univ_succ,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),hrs] at hh
  linarith only [hh]

theorem pair_upper_five {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n (Fin 5) ℝ) (E : Fin 5 → Matrix n n ℝ) (hE : FrozenPOVM E)
    (hunit : ∀ i, (Xᵀ*X) i i = 1)
    (i j : Fin 5) (hij : i ≠ j) (habs : |(Xᵀ*X) i j|≤1) :
    successNumerator X E / 5 ≤ (4+Real.sqrt (1-((Xᵀ*X) i j)^2))/5 := by
  let σ := Equiv.swap (0:Fin 5) i
  let τ := Equiv.swap (1:Fin 5) (σ.symm j)
  let e := τ.trans σ
  have hneq : σ.symm j ≠ 0 := by
    intro h
    have hh := congrArg σ h
    change σ (σ.symm j)=σ 0 at hh
    rw [Equiv.apply_symm_apply] at hh
    exact hij (by simpa [σ] using hh.symm)
  have he₀ : e 0=i := by
    have hs : τ 0=0 := Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hneq)
    simp [e,hs,σ]
  have he₁ : e 1=j := by simp [e,τ]
  let Y : Matrix n (Fin 5) ℝ := X.submatrix id e
  have hGram : ∀ a b, (Yᵀ*Y) a b = (Xᵀ*X) (e a) (e b) := by intro a b; rfl
  have hM : FrozenPOVM (E ∘ e) := by
    refine ⟨fun i => hE.1 (e i),fun i => hE.2.1 (e i),fun a b => ?_⟩
    simpa only [Function.comp_apply,Equiv.sum_comp e (fun i => E i a b)] using hE.2.2 a b
  have hs : successNumerator Y (E ∘ e)=successNumerator X E := by
    exact Equiv.sum_comp e (fun i => ∑ a, ∑ b, X a i * E i a b * X b i)
  have hsym : (Xᵀ*X) j i=(Xᵀ*X) i j := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,mul_comm]
  have h := pair_upper_five_aux Y (E ∘ e) hM (fun i => (hGram i i).trans (hunit _))
    ((Xᵀ*X) i j) (by rw [hGram,he₀,he₁]) (by rwa [hGram,he₀,he₁]) habs
  rwa [hs] at h

end EB93
