import FiveShift

open Matrix BigOperators

namespace EB93

noncomputable def polygonFive (i : Fin 5) (j : Fin 2) : ℝ :=
  let angle := Real.pi * (i.val : ℝ) / (5 : ℝ)
  if j.val = 0 then Real.cos angle else Real.sin angle

noncomputable def fiveGaps (θ : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![θ 1 - θ 0, θ 2 - θ 1, θ 3 - θ 2, θ 4 - θ 3, Real.pi + θ 0 - θ 4]

noncomputable def fiveGapPowers (k : ℕ) (g : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i => Real.cos (g i)^k

noncomputable def fivePairPowers (k : ℕ) (g : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i => Real.cos (g i + g (i+1))^k

def fiveParity (k : ℕ) : ℝ := (-1 : ℝ)^k

theorem five_parity_sq (k : ℕ) : (fiveParity k)^2 = 1 := by
  rw [fiveParity, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem five_sorted_gaps (θ : Fin 5 → ℝ) (h : Monotone θ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i < Real.pi) :
    (∀ i, 0 ≤ fiveGaps θ i) ∧ ∑ i, fiveGaps θ i = Real.pi := by
  constructor
  · intro i
    fin_cases i
    · exact sub_nonneg.mpr (h (by decide))
    · exact sub_nonneg.mpr (h (by decide))
    · exact sub_nonneg.mpr (h (by decide))
    · exact sub_nonneg.mpr (h (by decide))
    · change 0 ≤ Real.pi + θ 0 - θ 4
      linarith only [(hθ 0).1, (hθ 4).2]
  · simp [fiveGaps, Fin.sum_univ_succ]

theorem five_angle_gram (k : ℕ) (θ : Fin 5 → ℝ) :
    let X := signals k (fun i => angleVector (θ i))
    Xᵀ * X = fiveAngleGram (fun _ => fiveParity k) (fiveGapPowers k (fiveGaps θ))
      (fivePairPowers k (fiveGaps θ)) := by
  dsimp only
  have hcos (a b : ℝ) : Real.cos (a - b)^k = Real.cos (b - a)^k := by
    rw [← neg_sub b a, Real.cos_neg]
  have hwrap (a : ℝ) :
      fiveParity k * Real.cos (Real.pi + a)^k = Real.cos a^k := by
    rw [show Real.cos (Real.pi + a) = -Real.cos a by rw [add_comm, Real.cos_add_pi], neg_pow, ← mul_assoc]
    change (fiveParity k * fiveParity k) * _ = _
    rw [← pow_two, five_parity_sq, one_mul]
  ext i j
  rw [tensor_gram]
  simp only [angleVector, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← Real.cos_sub]
  fin_cases i <;> fin_cases j <;>
    norm_num [fiveAngleGram, fiveGapPowers, fivePairPowers, fiveGaps]
  all_goals try (rw [hcos])
  all_goals try (rw [← hwrap (θ 0 - θ 3)]; congr 3; ring)
  all_goals try (rw [← hwrap (θ 0 - θ 4)]; congr 3; ring)
  all_goals try (rw [← hwrap (θ 1 - θ 4)]; congr 3; ring)
  all_goals try (rw [hcos, ← hwrap (θ 0 - θ 3)]; congr 3; ring)
  all_goals try (rw [hcos, ← hwrap (θ 0 - θ 4)]; congr 3; ring)
  all_goals try (rw [hcos, ← hwrap (θ 1 - θ 4)]; congr 3; ring)

theorem five_polygon_angles (i : Fin 5) :
    polygonFive i = angleVector (Real.pi * (i.val : ℝ) / 5) := by
  funext j
  fin_cases j <;> rfl

theorem five_regular_gram (k : ℕ) :
    (signals k polygonFive)ᵀ * signals k polygonFive =
      fiveGram (fiveParity k) (Real.cos (Real.pi/5)^k) (Real.cos (2*(Real.pi/5))^k) := by
  let θ : Fin 5 → ℝ := fun i => Real.pi * (i.val : ℝ) / 5
  have hg (i : Fin 5) : fiveGaps θ i = Real.pi / 5 := by
    fin_cases i <;> norm_num [fiveGaps, θ] <;> ring
  have hv : polygonFive = fun i => angleVector (θ i) := funext five_polygon_angles
  rw [hv, five_angle_gram]
  have hg₁ : fiveGapPowers k (fiveGaps θ) = fun _ => Real.cos (Real.pi / 5)^k := by
    funext i; simp [fiveGapPowers, hg]
  have hg₂ : fivePairPowers k (fiveGaps θ) = fun _ => Real.cos (2*(Real.pi / 5))^k := by
    funext i; simp [fivePairPowers, hg, two_mul]
  rw [hg₁, hg₂]
  rfl

end EB93
