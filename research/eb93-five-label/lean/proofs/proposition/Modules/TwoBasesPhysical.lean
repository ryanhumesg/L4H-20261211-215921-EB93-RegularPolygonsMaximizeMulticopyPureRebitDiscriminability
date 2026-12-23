import GramDiagonalization

open Matrix BigOperators

namespace EB93

private noncomputable def h : ℝ := (Real.sqrt 2)⁻¹

private theorem h_sq : h * h = 1 / 2 := by
  have he : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  unfold h
  field_simp
  nlinarith only [he]

private def crossGram (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, a, b; 0, 1, b, a; a, b, 1, 0; b, a, 0, 1]

private noncomputable def hadamard : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (!![1,1,1,1; 1,1,-1,-1; 1,-1,1,-1; 1,-1,-1,1] : Matrix _ _ ℝ)

private theorem hadamard_orthogonal : hadamardᵀ * hadamard = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamard, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Matrix.smul_apply]

private theorem hadamard_symmetric : hadamardᵀ = hadamard := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def ev (a b : ℝ) : Fin 4 → ℝ := ![1+a+b, 1-a-b, 1+a-b, 1-a+b]

private theorem even_diagonal (a b : ℝ) :
    crossGram a b = hadamard * diagonal (ev a b) * hadamardᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, ev, crossGram, Fin.sum_univ_succ] <;> ring

private theorem hadamard_diag (f : Fin 4 → ℝ) (i : Fin 4) :
    (hadamard * diagonal f * hadamardᵀ) i i = (∑ j, f j) / 4 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases i <;> simp [hadamard, Fin.sum_univ_succ] <;> ring

private theorem pair_sqrt (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 1) :
    Real.sqrt (1 + t) + Real.sqrt (1 - t) = modeRoot t := by
  have ha : 0 ≤ 1 + t := by linarith
  have hb : 0 ≤ 1 - t := by linarith
  have hm : Real.sqrt (1 + t) * Real.sqrt (1 - t) = Real.sqrt (1 - t^2) := by
    rw [← Real.sqrt_mul ha]
    congr 1
    ring
  have hs : (Real.sqrt (1 + t) + Real.sqrt (1 - t)) ^ 2 = 2 + 2 * Real.sqrt (1 - t^2) := by
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, hm]
  unfold modeRoot
  rw [← hs, Real.sqrt_sq (by positivity)]

private theorem gram_even (c s : ℝ) (hc : c ^ 2 + s ^ 2 = 1) (m : ℕ) (hm : m ≠ 0) :
    let v : Fin 4 → Fin 2 → ℝ := ![![1,0], ![0,1], ![c,s], ![-s,c]]
    (signals (2*m) v)ᵀ * signals (2*m) v = crossGram ((c^2)^m) ((s^2)^m) := by
  dsimp only
  ext i j
  rw [tensor_gram]
  rw [show 2*m = m*2 by omega]
  have hc' : s ^ 2 + c ^ 2 = 1 := by linarith only [hc]
  fin_cases i <;> fin_cases j <;>
    simp [crossGram, ← pow_mul, mul_comm (-s) c, hm, ← sq, hc, hc'] <;> ring

noncomputable def rotationBases (c s : ℝ) : Fin 4 → Fin 2 → ℝ :=
  ![![1,0], ![0,1], ![c,s], ![-s,c]]

private theorem card_four_score (k : ℕ) (v : Fin 4 → Fin 2 → ℝ)
    (M : Fin 4 → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℝ) (d : ℝ)
    (he : successNumerator (signals k v) M = (Fintype.card (Fin 4) : ℝ) * d^2) :
    frozenSuccess k v M = d^2 := by
  unfold frozenSuccess
  rw [he]
  norm_num

theorem even_rotationBases_optimal (m : ℕ) (hm : m ≠ 0)
    (c s : ℝ) (hc : c^2 + s^2 = 1) :
    ∃ M, FrozenPOVM M ∧
      frozenSuccess (2*m) (rotationBases c s) M = evenScore ((c^2)^m) ((1-c^2)^m) ∧
      ∀ E, FrozenPOVM E → frozenSuccess (2*m) (rotationBases c s) E ≤
        frozenSuccess (2*m) (rotationBases c s) M := by
  let a := (c^2)^m
  let b := (1-c^2)^m
  have hc₀ : 0 ≤ c^2 := sq_nonneg _
  have hc₁ : c^2 ≤ 1 := by nlinarith only [hc, sq_nonneg s]
  have ha : 0 ≤ a := pow_nonneg hc₀ _
  have hb : 0 ≤ b := pow_nonneg (sub_nonneg.mpr hc₁) _
  have hab : a+b ≤ 1 := evenGram_domain m hm _ hc₀ hc₁
  have he : ∀ i, 0 ≤ ev a b i := by
    intro i
    fin_cases i <;> simp [ev] <;> linarith only [ha,hb,hab]
  let d := (modeRoot (a+b) + modeRoot (a-b)) / 4
  have hG : (signals (2*m) (rotationBases c s))ᵀ *
      signals (2*m) (rotationBases c s) = crossGram a b := by
    have hs : s^2 = 1-c^2 := by linarith only [hc]
    simpa only [rotationBases, hs] using gram_even c s hc m hm
  have hd : ∀ i, (hadamard * diagonal (fun j => Real.sqrt (ev a b j)) * hadamardᵀ) i i = d := by
    intro i
    rw [hadamard_diag]
    simp only [Fin.sum_univ_succ, ev, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have h₁ := pair_sqrt (a+b) (by linarith only [ha,hb]) hab
    have h₂ := pair_sqrt (a-b) (by linarith only [ha,hb,hab]) (by linarith only [ha,hb,hab])
    dsimp only [d]
    rw [← h₁, ← h₂]
    ring_nf
  obtain ⟨M,hM,hval,hmax⟩ := optimal_frozenPOVM_of_diagonalization
    (signals (2*m) (rotationBases c s)) hadamard (ev a b) d hadamard_orthogonal
    (by rw [← hadamard_symmetric, hadamard_symmetric] at ⊢; simpa only [hadamard_symmetric]
      using hadamard_orthogonal) he (hG.trans (even_diagonal a b)) hd
  refine ⟨M,hM,?_,fun E hE => div_le_div_of_nonneg_right (hmax E hE) (by norm_num)⟩
  rw [card_four_score _ _ _ _ hval]
  unfold evenScore d
  ring


private def oddGram (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, a, -b; 0, 1, b, a; a, b, 1, 0; -b, a, 0, 1]

private noncomputable def oddOrthogonal (p q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  h • (!![p,-q,-p,q; q,p,-q,-p; 1,0,1,0; 0,1,0,1] : Matrix _ _ ℝ)

private theorem odd_orthogonal (p q : ℝ) (hpq : p*p+q*q=1) :
    (oddOrthogonal p q)ᵀ * oddOrthogonal p q = 1 := by
  have hh : h^2 = 1/2 := by simpa only [pow_two] using h_sq
  have hq : q^2 = 1-p^2 := by nlinarith only [hpq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oddOrthogonal, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
      Matrix.smul_apply] <;>
    ring_nf <;> rw [hh, hq] <;> ring

private theorem odd_diagonal (r p q : ℝ) (hpq : p*p+q*q=1) :
    oddGram (r*p) (r*q) =
      oddOrthogonal p q * diagonal (![1+r,1+r,1-r,1-r] : Fin 4 → ℝ) *
        (oddOrthogonal p q)ᵀ := by
  have hh : h^2 = 1/2 := by simpa only [pow_two] using h_sq
  have hq : q^2 = 1-p^2 := by nlinarith only [hpq]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [oddOrthogonal, oddGram, Fin.sum_univ_succ] <;>
    ring_nf
  all_goals rw [hh]
  all_goals try rw [hq]
  all_goals ring

private theorem odd_diag (p q u v : ℝ) (hpq : p*p+q*q=1) (i : Fin 4) :
    (oddOrthogonal p q * diagonal (![u,u,v,v] : Fin 4 → ℝ) *
      (oddOrthogonal p q)ᵀ) i i = (u+v)/2 := by
  have hh : h^2 = 1/2 := by simpa only [pow_two] using h_sq
  have hq : q^2 = 1-p^2 := by nlinarith only [hpq]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases i <;> simp [oddOrthogonal, Fin.sum_univ_succ] <;>
    ring_nf
  all_goals rw [hh]
  all_goals try rw [hq]
  all_goals ring

private theorem gram_odd (c s : ℝ) (hc : c^2+s^2=1) (m : ℕ) :
    (signals (2*m+1) (rotationBases c s))ᵀ * signals (2*m+1) (rotationBases c s) =
      oddGram (c^(2*m+1)) (s^(2*m+1)) := by
  have hneg : (-s)^(2*m+1) = -(s^(2*m+1)) := by
    exact (show Odd (2*m+1) from ⟨m, rfl⟩).neg_pow s
  have hc' : s ^ 2 + c ^ 2 = 1 := by linarith only [hc]
  ext i j
  rw [tensor_gram]
  fin_cases i <;> fin_cases j <;>
    simp [rotationBases, oddGram, hneg, mul_comm (-s) c, ← sq, hc, hc'];
    rw [mul_comm s c, neg_add_cancel]

theorem odd_rotationBases_optimal (m : ℕ) (c s : ℝ) (hc : c^2+s^2=1) :
    ∃ M, FrozenPOVM M ∧
      frozenSuccess (2*m+1) (rotationBases c s) M =
        oddScore ((c^2)^(2*m+1)) ((1-c^2)^(2*m+1)) ∧
      ∀ E, FrozenPOVM E → frozenSuccess (2*m+1) (rotationBases c s) E ≤
        frozenSuccess (2*m+1) (rotationBases c s) M := by
  let k := 2*m+1
  let a := c^k
  let b := s^k
  let r := Real.sqrt (a^2+b^2)
  have hsq : r^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have hr : 0 < r := by
    by_contra! hz
    have hz' : r = 0 := le_antisymm hz (Real.sqrt_nonneg _)
    have ha : a = 0 := by nlinarith only [hsq, hz', sq_nonneg b]
    have hb : b = 0 := by nlinarith only [hsq, hz', sq_nonneg a]
    have hc' : c = 0 := eq_zero_of_pow_eq_zero ha
    have hs' : s = 0 := eq_zero_of_pow_eq_zero hb
    simp [hc',hs'] at hc
  have hc₀ : 0 ≤ c^2 := sq_nonneg _
  have hc₁ : c^2 ≤ 1 := by nlinarith only [hc, sq_nonneg s]
  have hs : s^2 = 1-c^2 := by linarith only [hc]
  have hpow : a^2+b^2 = (c^2)^k + (1-c^2)^k := by
    dsimp only [a,b]
    rw [← hs]
    simp only [← pow_mul, Nat.mul_comm k 2]
  have hr₁ : r ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [hsq,hpow]
    simpa using evenGram_domain k (by dsimp [k]; omega) _ hc₀ hc₁
  let p := a/r
  let q := b/r
  have hpq : p*p+q*q=1 := by
    dsimp only [p,q]
    field_simp
    nlinarith only [hsq]
  have hpa : r*p=a := by dsimp only [p]; field_simp
  have hqb : r*q=b := by dsimp only [q]; field_simp
  let O := oddOrthogonal p q
  let ev : Fin 4 → ℝ := ![1+r,1+r,1-r,1-r]
  let d : ℝ := (Real.sqrt (1+r) + Real.sqrt (1-r))/2
  have hO : Oᵀ * O = 1 := odd_orthogonal p q hpq
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have he : ∀ i, 0 ≤ ev i := by intro i; fin_cases i <;> simp [ev] <;> linarith only [hr,hr₁]
  have hG : (signals k (rotationBases c s))ᵀ * signals k (rotationBases c s) =
      O * diagonal ev * Oᵀ := (gram_odd c s hc m).trans (by
        simpa only [hpa,hqb] using odd_diagonal r p q hpq)
  have hd : ∀ i, (O * diagonal (fun j => Real.sqrt (ev j)) * Oᵀ) i i = d := by
    have hfun : (fun j => Real.sqrt (ev j)) = ![Real.sqrt (1+r),Real.sqrt (1+r),
        Real.sqrt (1-r),Real.sqrt (1-r)] := by ext j; fin_cases j <;> rfl
    rw [hfun]
    exact odd_diag p q _ _ hpq
  obtain ⟨M,hM,hval,hmax⟩ := optimal_frozenPOVM_of_diagonalization
    (signals k (rotationBases c s)) O ev d hO hO' he hG hd
  refine ⟨M,hM,?_,fun E hE => div_le_div_of_nonneg_right (hmax E hE) (by norm_num)⟩
  rw [card_four_score _ _ _ _ hval]
  change d^2 = oddScore ((c^2)^k) ((1-c^2)^k)
  have heq := pair_sqrt r (by linarith only [hr]) hr₁
  dsimp only [d]
  rw [heq]
  unfold modeRoot oddScore
  rw [← hpow, ← hsq, div_pow, Real.sq_sqrt (by positivity)]
  ring


/-- Columns with the same Gram matrix give the same optimal success. A
diagonal sign change and label reindexing can be included in the Gram data. -/
theorem frozenSuccess_le_of_diagonalization {k : ℕ} (v : Fin 4 → Fin 2 → ℝ)
    (E : Fin 4 → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℝ) (hE : FrozenPOVM E)
    (O : Matrix (Fin 4) (Fin 4) ℝ) (ev : Fin 4 → ℝ) (d : ℝ)
    (hO : Oᵀ * O = 1) (he : ∀ i, 0 ≤ ev i)
    (hG : (signals k v)ᵀ * signals k v = O * diagonal ev * Oᵀ)
    (hd : ∀ i, (O * diagonal (fun j => Real.sqrt (ev j)) * Oᵀ) i i = d) :
    frozenSuccess k v E ≤ d^2 := by
  obtain ⟨M,_,hval,hmax⟩ := optimal_frozenPOVM_of_diagonalization
    (signals k v) O ev d hO (mul_eq_one_comm.mp hO) he hG hd
  rw [← card_four_score k v M d hval]
  exact div_le_div_of_nonneg_right (hmax E hE) (by norm_num)

private theorem square_reindex (i : Fin 4) :
    polygonFour i = rotationBases (Real.sqrt 2 / 2) (Real.sqrt 2 / 2)
      ((Equiv.swap (1 : Fin 4) 2) i) := by
  have h3 : Real.pi * (3 : ℝ) / 4 = Real.pi - Real.pi / 4 := by ring
  have hcos : Real.cos (Real.pi * (2 : ℝ) / 4) = 0 := by
    convert Real.cos_pi_div_two using 2; ring
  have hsin : Real.sin (Real.pi * (2 : ℝ) / 4) = 1 := by
    convert Real.sin_pi_div_two using 2; ring
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [polygonFour, rotationBases, Equiv.swap_apply_def, Real.sin_pi_div_four,
      Real.cos_pi_div_four, Real.sin_pi_div_two, Real.cos_pi_div_two, h3,
      Real.cos_pi_sub, Real.sin_pi_sub, hcos, hsin]

private theorem frozenPOVM_reindex {n : Type*} [Fintype n] [DecidableEq n]
    (M : Fin 4 → Matrix n n ℝ) (hM : FrozenPOVM M) (e : Fin 4 ≃ Fin 4) :
    FrozenPOVM (M ∘ e) := by
  refine ⟨fun i => hM.1 (e i), fun i => hM.2.1 (e i), fun a b => ?_⟩
  simpa only [Function.comp_apply, e.sum_comp (fun i => M i a b)] using hM.2.2 a b

private theorem square_score_reindex (k : ℕ)
    (M : Fin 4 → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℝ) :
    frozenSuccess k polygonFour (M ∘ Equiv.swap (1 : Fin 4) 2) =
      frozenSuccess k (rotationBases (Real.sqrt 2 / 2) (Real.sqrt 2 / 2)) M := by
  unfold frozenSuccess successNumerator
  refine congrArg (fun x : ℝ => x / 4) ?_
  let F : Fin 4 → ℝ := fun i => ∑ a, ∑ b,
    tensorColumn k (rotationBases (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) i) a *
    M i a b * tensorColumn k (rotationBases (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) i) b
  simp only [signals, Matrix.of_apply, Function.comp_apply, square_reindex]
  exact Equiv.sum_comp (Equiv.swap (1 : Fin 4) 2) F

private theorem balanced_cos_sq : (Real.sqrt 2 / 2)^2 = 1/2 := by
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- The polygon POVM is universally optimal among canonical pairs of real
orthogonal bases. This is a support restriction of the admitted comparison. -/
theorem frozenFour_of_rotationBases (k : ℕ) (hk : 0 < k) :
    FrozenFour k (fun v => ∃ c s : ℝ, c^2+s^2=1 ∧ v=rotationBases c s) := by
  let t : ℝ := Real.sqrt 2 / 2
  have ht : t^2+t^2=1 := by rw [show t^2 = 1/2 from balanced_cos_sq]; norm_num
  have ht' : 1-t^2=1/2 := by rw [show t^2 = 1/2 from balanced_cos_sq]; norm_num
  rcases Nat.even_or_odd k with ⟨m,hm⟩ | ⟨m,hm⟩
  · have hm' : k = 2*m := by omega
    have hm₀ : m ≠ 0 := by omega
    rw [hm'] at hk ⊢
    obtain ⟨M,hM,hS,_⟩ := even_rotationBases_optimal m hm₀ t t ht
    have hmeasure := frozenPOVM_reindex M hM (Equiv.swap 1 2)
    refine ⟨_, hmeasure, ?_⟩
    rintro v ⟨c,s,hcs,rfl⟩ _ E hE
    obtain ⟨B,_,hB,hmax⟩ := even_rotationBases_optimal m hm₀ c s hcs
    rw [square_score_reindex, hS, ht', show t^2 = 1/2 from balanced_cos_sq]
    refine (hmax E hE).trans ?_
    rw [hB]
    exact evenScore_le_balanced m (c^2) (sq_nonneg c) (by nlinarith only [hcs, sq_nonneg s])
  · subst k
    obtain ⟨M,hM,hS,_⟩ := odd_rotationBases_optimal m t t ht
    have hmeasure := frozenPOVM_reindex M hM (Equiv.swap 1 2)
    refine ⟨_, hmeasure, ?_⟩
    rintro v ⟨c,s,hcs,rfl⟩ _ E hE
    obtain ⟨B,_,hB,hmax⟩ := odd_rotationBases_optimal m c s hcs
    rw [square_score_reindex, hS, ht', show t^2 = 1/2 from balanced_cos_sq]
    refine (hmax E hE).trans ?_
    rw [hB]
    exact oddScore_le_balanced (2*m+1) (c^2) (sq_nonneg c)
      (by nlinarith only [hcs, sq_nonneg s])


/-- Orthogonal covariance, signs, and label order for literal tensor signals. -/
def TwoOrthogonalBases (v : Fin 4 → Fin 2 → ℝ) : Prop :=
  ∃ e : Fin 4 ≃ Fin 4, ∃ a b : Fin 2 → ℝ, ∃ c s : ℝ, ∃ ε : Fin 4 → ℝ,
    (a 0 ^ 2 + a 1 ^ 2 = 1) ∧ (b 0 ^ 2 + b 1 ^ 2 = 1) ∧
    a 0 * b 0 + a 1 * b 1 = 0 ∧ c^2+s^2=1 ∧ (∀ i, ε i ^ 2 = 1) ∧
    ∀ i j, v i j = ε i * (rotationBases c s (e i) 0 * a j +
      rotationBases c s (e i) 1 * b j)

private theorem twoBases_gram {k : ℕ} {v : Fin 4 → Fin 2 → ℝ}
    (e : Fin 4 ≃ Fin 4) (a b : Fin 2 → ℝ) (c s : ℝ) (ε : Fin 4 → ℝ)
    (ha : a 0 ^ 2 + a 1 ^ 2 = 1) (hb : b 0 ^ 2 + b 1 ^ 2 = 1)
    (hab : a 0 * b 0 + a 1 * b 1 = 0)
    (hv : ∀ i j, v i j = ε i * (rotationBases c s (e i) 0 * a j +
      rotationBases c s (e i) 1 * b j)) (i j : Fin 4) :
    ((signals k v)ᵀ * signals k v) i j = ε i ^ k * ε j ^ k *
      ((signals k (rotationBases c s))ᵀ * signals k (rotationBases c s)) (e i) (e j) := by
  rw [tensor_gram, tensor_gram]
  simp only [hv]
  have hq (p q r t : ℝ) :
      (p*a 0+q*b 0)*(r*a 0+t*b 0)+(p*a 1+q*b 1)*(r*a 1+t*b 1) = p*r+q*t := by
    linear_combination (norm := ring) p*r*ha + q*t*hb + (p*t+q*r)*hab
  rw [show ∀ x y p q r t : ℝ,
    (x*(p*a 0+q*b 0))*(y*(r*a 0+t*b 0))+(x*(p*a 1+q*b 1))*(y*(r*a 1+t*b 1)) =
      x*y*((p*a 0+q*b 0)*(r*a 0+t*b 0)+(p*a 1+q*b 1)*(r*a 1+t*b 1)) by
      intros; ring, hq, mul_pow, mul_pow]

private theorem signed_reindex_diagonal (e : Fin 4 ≃ Fin 4) (w : Fin 4 → ℝ)
    (O : Matrix (Fin 4) (Fin 4) ℝ) (f : Fin 4 → ℝ) (i j : Fin 4) :
    let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i t => w i * O (e i) t
    (R * diagonal f * Rᵀ) i j = w i * w j * (O * diagonal f * Oᵀ) (e i) (e j) := by
  dsimp only
  change (∑ t, (((Matrix.of fun i t => w i * O (e i) t) * diagonal f) i t) *
      (w j * O (e j) t)) = w i * w j * ∑ t, ((O * diagonal f) (e i) t) * O (e j) t
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [show ((Matrix.of fun i t => w i * O (e i) t) * diagonal f) i t =
    w i * O (e i) t * f t from Matrix.mul_diagonal ..]
  rw [show (O * diagonal f) (e i) t = O (e i) t * f t from Matrix.mul_diagonal ..]
  ring

private theorem signed_reindex_orthogonal (e : Fin 4 ≃ Fin 4) (w : Fin 4 → ℝ)
    (hw : ∀ i, w i^2=1) (O : Matrix (Fin 4) (Fin 4) ℝ) (ho : Oᵀ * O = 1) :
    let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i t => w i * O (e i) t
    Rᵀ * R = 1 := by
  dsimp only
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  simp_rw [show ∀ w a b : ℝ, (w*a)*(w*b) = w^2*(a*b) by intros; ring, hw, one_mul]
  rw [e.sum_comp (fun t => O t i * O t j)]
  exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) ho

theorem signed_gram_certificate {k : ℕ} {v : Fin 4 → Fin 2 → ℝ}
    (e : Fin 4 ≃ Fin 4) (w : Fin 4 → ℝ) (hw : ∀ i, w i^2=1)
    (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ i j, ((signals k v)ᵀ * signals k v) i j = w i*w j*G (e i) (e j))
    (O : Matrix (Fin 4) (Fin 4) ℝ) (f : Fin 4 → ℝ) (d : ℝ)
    (ho : Oᵀ*O=1) (hf : ∀ i, 0≤f i) (hdiag : G=O*diagonal f*Oᵀ)
    (hd : ∀ i, (O*diagonal (fun j => Real.sqrt (f j))*Oᵀ) i i=d)
    (E : Fin 4 → Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℝ) (hE : FrozenPOVM E) :
    frozenSuccess k v E ≤ d^2 := by
  let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => w i * O (e i) j
  refine frozenSuccess_le_of_diagonalization v E hE R f d
    (signed_reindex_orthogonal e w hw O ho) hf ?_ ?_
  · ext i j
    rw [hG, hdiag]
    exact (signed_reindex_diagonal e w O f i j).symm
  · intro i
    rw [show (R * diagonal (fun j => Real.sqrt (f j)) * Rᵀ) i i = _ from
      signed_reindex_diagonal e w O _ i i, hd, ← pow_two, hw, one_mul]


theorem frozenFour_of_twoOrthogonalBases (k : ℕ) (hk : 0 < k) :
    FrozenFour k TwoOrthogonalBases := by
  obtain ⟨M,hM,hmax⟩ := frozenFour_of_rotationBases k hk
  refine ⟨M,hM,?_⟩
  rintro v ⟨e, a,b,c,s, ε, ha,hb,hab,hcs,hε,hv⟩ _ E hE
  let w : Fin 4 → ℝ := fun i => ε i ^ k
  have hw (i : Fin 4) : w i^2 = 1 := by
    dsimp only [w]
    rw [← pow_mul, Nat.mul_comm, pow_mul, hε, one_pow]
  have hUnit (i : Fin 4) : rotationBases c s i 0 ^ 2 + rotationBases c s i 1 ^ 2 = 1 := by
    fin_cases i <;> simp [rotationBases, hcs, add_comm]
  have hG := twoBases_gram (k := k) e a b c s ε ha hb hab hv
  let u := rotationBases c s
  have hTransfer (O : Matrix (Fin 4) (Fin 4) ℝ) (f : Fin 4 → ℝ) (d : ℝ)
      (ho : Oᵀ*O=1) (hf : ∀ i, 0≤f i)
      (hg : (signals k u)ᵀ * signals k u = O*diagonal f*Oᵀ)
      (hd : ∀ i, (O*diagonal (fun j => Real.sqrt (f j))*Oᵀ) i i=d) :
      frozenSuccess k v E ≤ frozenSuccess k polygonFour M := by
    obtain ⟨F,hF,hval,_⟩ := optimal_frozenPOVM_of_diagonalization
      (signals k u) O f d ho (mul_eq_one_comm.mp ho) hf hg hd
    have hs := card_four_score k u F d hval
    exact (signed_gram_certificate e w hw _ hG O f d ho hf hg hd E hE).trans
      (hs ▸ hmax u ⟨c,s,hcs,rfl⟩ hUnit F hF)
  rcases Nat.even_or_odd k with ⟨m,hm⟩ | ⟨m,hm⟩
  · have hk' : k = 2*m := by omega
    have hm₀ : m ≠ 0 := by omega
    let A := (c^2)^m
    let B := (s^2)^m
    have hA : 0 ≤ A := pow_nonneg (sq_nonneg _) _
    have hB : 0 ≤ B := pow_nonneg (sq_nonneg _) _
    have hAB : A+B ≤ 1 := by
      have hs : s^2 = 1-c^2 := by linarith only [hcs]
      simpa only [A,B,hs] using evenGram_domain m hm₀ (c^2) (sq_nonneg c)
        (by linarith only [hcs, sq_nonneg s])
    have he : ∀ i, 0 ≤ ev A B i := by
      intro i
      fin_cases i <;> simp [ev] <;> linarith only [hA,hB,hAB]
    let r := fun j => Real.sqrt (ev A B j)
    refine hTransfer hadamard (ev A B) ((∑ j, r j)/4) hadamard_orthogonal he ?_ ?_
    · rw [hk']
      exact (gram_even c s hcs m hm₀).trans (even_diagonal A B)
    · exact hadamard_diag r
  · let A := c^k
    let B := s^k
    let r := Real.sqrt (A^2+B^2)
    have hsq : r^2 = A^2+B^2 := Real.sq_sqrt (by positivity)
    have hr : 0 < r := by
      by_contra! hz
      have hz' : r = 0 := le_antisymm hz (Real.sqrt_nonneg _)
      have hA : A = 0 := by nlinarith only [hsq, hz', sq_nonneg B]
      have hB : B = 0 := by nlinarith only [hsq, hz', sq_nonneg A]
      simp [eq_zero_of_pow_eq_zero (show c^k = 0 from hA),
        eq_zero_of_pow_eq_zero (show s^k = 0 from hB)] at hcs
    have hr₁ : r ≤ 1 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [hsq]
      have hs : 1-c^2 = s^2 := by linarith only [hcs]
      have hbound := evenGram_domain k (by omega) (c^2) (sq_nonneg c)
        (by linarith only [hcs, sq_nonneg s])
      simpa only [hs, ← pow_mul, Nat.mul_comm k 2, A, B, one_pow] using hbound
    let p := A/r
    let q := B/r
    have hpq : p*p+q*q=1 := by
      dsimp only [p,q]
      field_simp
      nlinarith only [hsq]
    have hpa : r*p=A := by dsimp only [p]; field_simp
    have hqb : r*q=B := by dsimp only [q]; field_simp
    let f : Fin 4 → ℝ := ![1+r,1+r,1-r,1-r]
    have hf : ∀ i, 0 ≤ f i := by intro i; fin_cases i <;> simp [f] <;> linarith only [hr,hr₁]
    refine hTransfer (oddOrthogonal p q) f
      ((Real.sqrt (1+r)+Real.sqrt (1-r))/2) (odd_orthogonal p q hpq) hf ?_ ?_
    · have hGram : (signals k u)ᵀ * signals k u = oddGram A B := by
        dsimp only [A,B,u]
        rw [hm]
        exact gram_odd c s hcs m
      exact hGram.trans (by simpa only [hpa,hqb] using odd_diagonal r p q hpq)
    · have hfun : (fun j => Real.sqrt (f j)) = ![Real.sqrt (1+r),Real.sqrt (1+r),
          Real.sqrt (1-r),Real.sqrt (1-r)] := by ext j; fin_cases j <;> rfl
      rw [hfun]
      exact odd_diag p q _ _ hpq

theorem square_even_witness (m : ℕ) (hm : m ≠ 0) :
    ∃ M, FrozenPOVM M ∧ frozenSuccess (2*m) polygonFour M =
      evenScore ((1/2)^m) ((1/2)^m) := by
  let t : ℝ := Real.sqrt 2 / 2
  have ht₀ : t^2=1/2 := balanced_cos_sq
  have ht : t^2+t^2=1 := by rw [ht₀]; norm_num
  have ht₁ : 1-t^2=1/2 := by rw [ht₀]; norm_num
  obtain ⟨M,hM,hval,_⟩ := even_rotationBases_optimal m hm t t ht
  refine ⟨M ∘ Equiv.swap (1 : Fin 4) 2, frozenPOVM_reindex M hM _, ?_⟩
  rw [square_score_reindex,hval,ht₁,ht₀]

theorem square_odd_witness (m : ℕ) :
    ∃ M, FrozenPOVM M ∧ frozenSuccess (2*m+1) polygonFour M =
      oddScore ((1/2)^(2*m+1)) ((1/2)^(2*m+1)) := by
  let t : ℝ := Real.sqrt 2 / 2
  have ht₀ : t^2=1/2 := balanced_cos_sq
  have ht : t^2+t^2=1 := by rw [ht₀]; norm_num
  have ht₁ : 1-t^2=1/2 := by rw [ht₀]; norm_num
  obtain ⟨M,hM,hval,_⟩ := odd_rotationBases_optimal m t t ht
  refine ⟨M ∘ Equiv.swap (1 : Fin 4) 2, frozenPOVM_reindex M hM _, ?_⟩
  rw [square_score_reindex,hval,ht₁,ht₀]

end EB93
