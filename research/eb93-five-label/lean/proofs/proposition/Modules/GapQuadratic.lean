import FiveReference

open Matrix BigOperators

namespace EB93

theorem five_sum_next (u : Fin 5 → ℝ) : (∑ i, u (i+1)) = ∑ i, u i := by
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) u

theorem five_cyclic_sq_bound (u : Fin 5 → ℝ) (hu : ∑ i,u i = 0) :
    (∑ i,(u i+u (i+1))^2) ≤ (21/8 : ℝ) * ∑ i,u i^2 := by
  have hs : 0 ≤ ∑ i : Fin 5, (u (i+1)+u (i+4)-(5/8 : ℝ)*u i)^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have ht : (∑ i : Fin 5, u i)^2 = 0 := by rw [hu]; norm_num
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hs ht ⊢
  simp only [
    show (Fin.succ (0 : Fin 4)) = (1 : Fin 5) by decide,
    show (Fin.succ (Fin.succ (0 : Fin 3))) = (2 : Fin 5) by decide,
    show (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))) = (3 : Fin 5) by decide,
    show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))))) = (4 : Fin 5) by decide,
    show (0 : Fin 5)+1=1 by decide, show (1 : Fin 5)+1=2 by decide,
    show (2 : Fin 5)+1=3 by decide, show (3 : Fin 5)+1=4 by decide, show (4 : Fin 5)+1=0 by decide,
    show (0 : Fin 5)+4=4 by decide, show (1 : Fin 5)+4=0 by decide,
    show (2 : Fin 5)+4=1 by decide, show (3 : Fin 5)+4=2 by decide, show (4 : Fin 5)+4=3 by decide] at hs ⊢
  simp only [
    show (Fin.succ (0 : Fin 4)) = (1 : Fin 5) by decide,
    show (Fin.succ (Fin.succ (0 : Fin 3))) = (2 : Fin 5) by decide,
    show (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))) = (3 : Fin 5) by decide,
    show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))))) = (4 : Fin 5) by decide] at ht
  have hsmall : 0 ≤ (1/64 : ℝ)*(u 0^2+u 1^2+u 2^2+u 3^2+u 4^2) := by positivity
  nlinarith only [hs, ht, hsmall]

noncomputable def angularPower (k : ℕ) (x : ℝ) : ℝ := Real.cos x ^ k

noncomputable def angularSlope (k : ℕ) (x : ℝ) : ℝ :=
  -(k : ℝ) * Real.cos x^(k-1) * Real.sin x

noncomputable def angularResidual (k : ℕ) (x y : ℝ) : ℝ :=
  angularPower k x - angularPower k y - angularSlope k y*(x-y)

noncomputable def gapMean (k : ℕ) (g : Fin 5 → ℝ) : ℝ := (∑ i, fiveGapPowers k g i)/5
noncomputable def pairMean (k : ℕ) (g : Fin 5 → ℝ) : ℝ := (∑ i, fivePairPowers k g i)/5

theorem five_residual_sum (k : ℕ) (g : Fin 5 → ℝ) {m : ℝ}
    (hm : (∑ i,g i) = 5*m) :
    (∑ i, angularResidual k (g i) m) = 5*(gapMean k g-angularPower k m) := by
  simp only [angularResidual, gapMean, fiveGapPowers, angularPower]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hm]
  simp
  ring

theorem five_pair_residual_sum (k : ℕ) (g : Fin 5 → ℝ) {m : ℝ}
    (hm : (∑ i,g i) = 5*m) :
    (∑ i, angularResidual k (g i+g (i+1)) (2*m)) =
      5*(pairMean k g-angularPower k (2*m)) := by
  simp only [angularResidual, pairMean, fivePairPowers, angularPower]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, five_sum_next, hm]
  simp
  ring

theorem five_residual_comparison (k : ℕ) (g : Fin 5 → ℝ) {m A B r : ℝ}
    (hm : (∑ i,g i) = 5*m) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hsafety : r * B * (21/8) ≤ A)
    (hs : ∀ i, A*(g i-m)^2 ≤ angularResidual k (g i) m)
    (hp : ∀ i, angularResidual k (g i+g (i+1)) (2*m) ≤ B*(g i+g (i+1)-2*m)^2) :
    angularPower k m ≤ gapMean k g ∧
      r * (pairMean k g-angularPower k (2*m)) ≤ gapMean k g-angularPower k m := by
  let u : Fin 5 → ℝ := fun i => g i-m
  have hu : ∑ i,u i = 0 := by
    simp [u, Finset.sum_sub_distrib, hm, nsmul_eq_mul]
  have hs' := Finset.sum_le_sum (s := Finset.univ) fun i _ => hs i
  rw [← Finset.mul_sum, five_residual_sum k g hm] at hs'
  have hp' := Finset.sum_le_sum (s := Finset.univ) fun i _ => hp i
  rw [← Finset.mul_sum, five_pair_residual_sum k g hm] at hp'
  have he (i : Fin 5) : g i+g (i+1)-2*m = u i+u (i+1) := by dsimp [u]; ring
  simp only [he] at hp'
  have hc := five_cyclic_sq_bound u hu
  have hpos : 0 ≤ ∑ i,u i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h := (mul_le_mul_of_nonneg_left hc hB)
  have h' := mul_le_mul_of_nonneg_left (hp'.trans h) hr
  have hh := mul_le_mul_of_nonneg_right hsafety hpos
  change A * ∑ i,u i^2 ≤ _ at hs'
  constructor
  · linarith only [hs', mul_nonneg hA hpos]
  · nlinarith only [h', hh, hs']

end EB93
