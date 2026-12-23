import FiveAllSmall

open Matrix BigOperators

namespace EB93

theorem literal_five_of_gap_bounds (k : ℕ) (ℓ : ℝ)
    (hsep : FiveSeparatedTraceBound k ℓ) (hclose : FiveClosePairBound k ℓ) :
    let B := Fin k → Fin 2
    let poly : Fin 5 → Fin 2 → ℝ := fun i j =>
      let angle := Real.pi * (i.val : ℝ) / (5 : ℝ)
      if j.val = 0 then Real.cos angle else Real.sin angle
    let tv (v : Fin 2 → ℝ) (a : B) : ℝ := ∏ t : Fin k, v (a t)
    let povm (E : Fin 5 → Matrix B B ℝ) : Prop :=
      (∀ i a b, E i a b = E i b a) ∧
      (∀ i (x : B → ℝ), 0 ≤ ∑ a, ∑ b, x a * E i a b * x b) ∧
      ∀ a b, ∑ i, E i a b = if a = b then 1 else 0
    let score (v : Fin 5 → Fin 2 → ℝ) (E : Fin 5 → Matrix B B ℝ) : ℝ :=
      (∑ i, ∑ a, ∑ b, tv (v i) a * E i a b * tv (v i) b) / (5 : ℝ)
    ∃ M, povm M ∧ ∀ v, (∀ i, v i 0 ^ 2 + v i 1 ^ 2 = 1) →
      ∀ E, povm E → score v E ≤ score poly M := by
  exact frozen_five_of_gap_bounds k ℓ hsep hclose

end EB93
