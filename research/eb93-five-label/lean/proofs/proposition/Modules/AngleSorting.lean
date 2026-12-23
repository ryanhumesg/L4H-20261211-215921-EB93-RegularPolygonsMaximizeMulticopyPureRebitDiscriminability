import GramDiagonalization
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Matrix

namespace EB93

noncomputable def angleVector (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]

theorem unit_rebit_projective_angle (v : Fin 2 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < Real.pi ∧ ∃ s : ℝ, s ^ 2 = 1 ∧
      ∀ j, v j = s * angleVector θ j := by
  let s : ℝ := if 0 < v 1 ∨ v 1 = 0 ∧ 0 ≤ v 0 then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hs₂ : s ^ 2 = 1 := by rcases hs with h | h <;> simp [h]
  let x := s * v 0
  let y := s * v 1
  have hxy : x^2 + y^2 = 1 := by simp only [x, y, mul_pow, hs₂, one_mul, hv]
  have hy : 0 ≤ y := by
    dsimp only [y,s]
    split_ifs with h
    · rcases h with hh | hh
      · linarith only [hh]
      · rw [hh.1]
        simp
    · push Not at h
      linarith only [h.1]
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> nlinarith only [hxy, sq_nonneg y]
  have hx' : -1 < x := by
    by_contra! hn
    have he : x = -1 := le_antisymm hn hx.1
    have hy' : y = 0 := by nlinarith only [hxy, he]
    have hv₁ : v 1 = 0 := by
      rcases hs with h | h <;> simpa [y, h] using hy'
    have hv₀ : v 0 = 1 ∨ v 0 = -1 := by
      have hzero : (v 0-1)*(v 0+1)=0 := by rw [hv₁] at hv; nlinarith only [hv]
      rcases mul_eq_zero.mp hzero with h | h
      · left; linarith only [h]
      · right; linarith only [h]
    rcases hv₀ with h | h <;> norm_num [x,s,h,hv₁] at he
  refine ⟨Real.arccos x, Real.arccos_nonneg _, Real.arccos_lt_pi.mpr hx', s, hs₂, ?_⟩
  have hcos := Real.cos_arccos hx.1 hx.2
  have hsin : Real.sin (Real.arccos x) = y := by
    rw [Real.sin_arccos, show 1-x^2=y^2 by linarith only [hxy], Real.sqrt_sq hy]
  intro j
  fin_cases j
  · change v 0 = s * Real.cos (Real.arccos x)
    rw [hcos]
    dsimp only [x]
    rw [← mul_assoc, ← pow_two, hs₂, one_mul]
  · change v 1 = s * Real.sin (Real.arccos x)
    rw [hsin]
    dsimp only [y]
    rw [← mul_assoc, ← pow_two, hs₂, one_mul]

theorem sorted_projective_rebits (v : Fin 4 → Fin 2 → ℝ)
    (hv : ∀ i, v i 0 ^ 2 + v i 1 ^ 2 = 1) :
    ∃ e : Fin 4 ≃ Fin 4, ∃ θ s : Fin 4 → ℝ, Monotone θ ∧
      (∀ i, 0 ≤ θ i ∧ θ i < Real.pi ∧ s i ^ 2 = 1) ∧
      ∀ i j, v (e i) j = s i * angleVector (θ i) j := by
  choose θ hθ₀ hθ₁ s hs hvs using fun i => unit_rebit_projective_angle (v i) (hv i)
  let e := Tuple.sort θ
  exact ⟨e, θ ∘ e, s ∘ e, Tuple.monotone_sort θ, fun i => ⟨hθ₀ (e i),hθ₁ (e i),hs (e i)⟩,
    fun i => hvs (e i)⟩

theorem tensor_gram_angle (k : ℕ) (θ : Fin 4 → ℝ) (i j : Fin 4) :
    let X := signals k (fun i => angleVector (θ i))
    (Xᵀ * X) i j = Real.cos (θ i - θ j)^k := by
  dsimp only
  rw [tensor_gram]
  simp [angleVector, Real.cos_sub]

theorem sorted_angles_gaps (θ : Fin 4 → ℝ) (h : Monotone θ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i < Real.pi) :
    let g0 := θ 1 - θ 0
    let g1 := θ 2 - θ 1
    let g2 := θ 3 - θ 2
    let g3 := Real.pi + θ 0 - θ 3
    0 ≤ g0 ∧ 0 ≤ g1 ∧ 0 ≤ g2 ∧ 0 ≤ g3 ∧ g0+g1+g2+g3=Real.pi := by
  dsimp only
  refine ⟨sub_nonneg.mpr (h (by decide)), sub_nonneg.mpr (h (by decide)),
    sub_nonneg.mpr (h (by decide)), ?_, by ring⟩
  linarith only [(hθ 0).1,(hθ 3).2]


end EB93
