import Mathlib

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 0 < k →
    let N : ℕ := 5
    let basisIndex := Fin k → Fin 2
    let polygon : Fin N → Fin 2 → ℝ := fun i j =>
      let angle := Real.pi * (i.val : ℝ) / (N : ℝ)
      if j.val = 0 then Real.cos angle else Real.sin angle
    let tensorVector (v : Fin 2 → ℝ) (a : basisIndex) : ℝ :=
      Finset.prod Finset.univ (fun t : Fin k => v (a t))
    let isPOVM (M : Fin N → Matrix basisIndex basisIndex ℝ) : Prop :=
      (∀ i a b, M i a b = M i b a) ∧
      (∀ i (x : basisIndex → ℝ),
        0 ≤ Finset.sum Finset.univ (fun a =>
          Finset.sum Finset.univ (fun b => x a * M i a b * x b))) ∧
      (∀ a b : basisIndex,
        Finset.sum Finset.univ (fun i => M i a b) =
          (if a = b then (1 : ℝ) else 0))
    let success (v : Fin N → Fin 2 → ℝ)
        (M : Fin N → Matrix basisIndex basisIndex ℝ) : ℝ :=
      Finset.sum Finset.univ (fun i =>
        Finset.sum Finset.univ (fun a =>
          Finset.sum Finset.univ (fun b =>
            tensorVector (v i) a * M i a b * tensorVector (v i) b))) / (N : ℝ)
    ∃ M : Fin N → Matrix basisIndex basisIndex ℝ, isPOVM M ∧
      ∀ v : Fin N → Fin 2 → ℝ, (∀ i, v i 0 ^ 2 + v i 1 ^ 2 = 1) →
        ∀ E : Fin N → Matrix basisIndex basisIndex ℝ, isPOVM E →
          success v E ≤ success polygon M
