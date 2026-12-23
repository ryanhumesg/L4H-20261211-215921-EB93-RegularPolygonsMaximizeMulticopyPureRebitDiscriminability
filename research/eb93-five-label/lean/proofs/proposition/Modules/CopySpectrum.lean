import FiveGramPSD

open Matrix BigOperators

namespace EB93

private theorem eigenvalue_nonnegative {G : Matrix (Fin 5) (Fin 5) ℝ} (hG : G.PosSemidef)
    (v : Fin 5 → ℝ) (hv : v 0 = 1) (z : ℝ) (he : G *ᵥ v = z • v) : 0 ≤ z := by
  have h := hG.dotProduct_mulVec_nonneg v
  rw [he, dotProduct_smul] at h
  have hp : 0 < star v ⬝ᵥ v := by
    have h₁ := Finset.single_le_sum (s := Finset.univ) (f := fun i => v i * v i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ 0)
    rw [hv,one_mul] at h₁
    simp only [dotProduct,Pi.star_apply,star_trivial]
    exact zero_lt_one.trans_le h₁
  exact nonneg_of_mul_nonneg_left h (by simpa using hp)

theorem five_even_gram_eigenvalues_nonneg (a b : ℝ) (h : (fiveGram 1 a b).PosSemidef) :
    0 ≤ 1+2*a+2*b ∧ 0 ≤ 1+2*pentagonCosTwo*a-2*pentagonCos*b ∧
      0 ≤ 1-2*pentagonCos*a+2*pentagonCosTwo*b := by
  let v0 : Fin 5 → ℝ := ![1,1,1,1,1]
  let v1 : Fin 5 → ℝ := ![1,pentagonCosTwo,-pentagonCos,-pentagonCos,pentagonCosTwo]
  let v2 : Fin 5 → ℝ := ![1,-pentagonCos,pentagonCosTwo,pentagonCosTwo,-pentagonCos]
  refine ⟨eigenvalue_nonnegative h v0 rfl _ ?_, eigenvalue_nonnegative h v1 rfl _ ?_,
    eigenvalue_nonnegative h v2 rfl _ ?_⟩
  · funext i
    fin_cases i <;> norm_num [fiveGram,v0,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
  · funext i
    fin_cases i <;> norm_num [fiveGram,v1,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    all_goals rw [pentagonCos_eq,pentagonCosTwo_eq]
    all_goals ring_nf
    all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
    all_goals ring
  · funext i
    fin_cases i <;> norm_num [fiveGram,v2,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    all_goals rw [pentagonCos_eq,pentagonCosTwo_eq]
    all_goals ring_nf
    all_goals rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
    all_goals ring


noncomputable def copyC (odd : Bool) : Fin 3 → ℝ :=
  if odd then ![-1,-pentagonCosTwo,pentagonCos] else ![1,pentagonCosTwo,-pentagonCos]

noncomputable def copyD : Fin 3 → ℝ := ![1,-pentagonCos,pentagonCosTwo]

def copyW : Fin 3 → ℝ := ![1,2,2]

def copySign (odd : Bool) : ℝ := if odd then -1 else 1

noncomputable def copyEig (odd : Bool) (a b : ℝ) (i : Fin 3) : ℝ :=
  1+2*copyC odd i*a+2*copyD i*b

theorem copy_eig_nonneg (odd : Bool) (a b : ℝ) (h : (fiveGram (copySign odd) a b).PosSemidef) :
    ∀ i, 0 ≤ copyEig odd a b i := by
  cases odd
  · obtain ⟨h0,h1,h2⟩ := five_even_gram_eigenvalues_nonneg a b h
    intro i
    fin_cases i <;> norm_num [copyEig,copyD,copyC] <;> linarith only [h0,h1,h2]
  · obtain ⟨h0,h1,h2⟩ := five_odd_gram_eigenvalues_nonneg a b h
    intro i
    fin_cases i <;> norm_num [copyEig,copyD,copyC] <;> linarith only [h0,h1,h2]

theorem copy_trace (odd : Bool) (a b : ℝ) (he : ∀ i, 0 ≤ copyEig odd a b i) :
    fiveTraceRoot (copySign odd) a b = ∑ i, copyW i * Real.sqrt (copyEig odd a b i) := by
  cases odd
  · have h0 := he 0
    have h1 := he 1
    have h2 := he 2
    norm_num [copyEig,copyD,copyC] at h0 h1 h2
    rw [show copySign false = 1 from rfl, five_even_sqrt_trace a b
      (by linarith only [h0]) (by linarith only [h1]) (by linarith only [h2])]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    ring_nf
  · have h0 := he 0
    have h1 := he 1
    have h2 := he 2
    norm_num [copyEig,copyD,copyC] at h0 h1 h2
    rw [show copySign true = -1 from rfl, five_odd_sqrt_trace a b
      (by linarith only [h0]) (by linarith only [h1]) (by linarith only [h2])]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    ring_nf

noncomputable def copySlopeA (odd : Bool) (a b : ℝ) : ℝ :=
  ∑ i, copyW i * (copyC odd i / Real.sqrt (copyEig odd a b i))

noncomputable def copySlopeB (odd : Bool) (a b : ℝ) : ℝ :=
  ∑ i, copyW i * (copyD i / Real.sqrt (copyEig odd a b i))

private theorem sqrt_support {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.sqrt x - Real.sqrt y ≤ (x-y)/(2*Real.sqrt y) := by
  rw [le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 hy))]
  nlinarith only [sq_nonneg (Real.sqrt x-Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy.le]

theorem copy_trace_tangent (odd : Bool) (a b a₀ b₀ : ℝ)
    (he : ∀ i, 0 ≤ copyEig odd a b i) (href : ∀ i, 0 < copyEig odd a₀ b₀ i) :
    fiveTraceRoot (copySign odd) a b - fiveTraceRoot (copySign odd) a₀ b₀ ≤
      copySlopeA odd a₀ b₀*(a-a₀)+copySlopeB odd a₀ b₀*(b-b₀) := by
  rw [copy_trace odd a b he,copy_trace odd a₀ b₀ (fun i => (href i).le),← Finset.sum_sub_distrib]
  unfold copySlopeA copySlopeB
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hw : 0 ≤ copyW i := by fin_cases i <;> norm_num [copyW]
  rw [← mul_sub]
  have h := mul_le_mul_of_nonneg_left (sqrt_support (he i) (href i)) hw
  refine h.trans_eq ?_
  unfold copyEig
  field_simp [ne_of_gt (Real.sqrt_pos.2 (href i)),copyEig]
  ring

theorem copy_parity (k : ℕ) : fiveParity k = copySign (k % 2 = 1) := by
  unfold fiveParity
  nth_rw 1 [← Nat.mod_add_div k 2]
  rw [pow_add,pow_mul,neg_sq]
  simp only [one_pow,mul_one]
  have hr : k % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h <;> simp [copySign,h]

end EB93
