import MiddleEndpoint

open Set Matrix BigOperators

namespace EB93

private theorem sine_lower {x : ℝ} (hx : x ∈ Icc (Real.pi/6) (Real.pi/2)) :
    (1:ℝ)/2 ≤ Real.sin x := by
  rw [← Real.sin_pi_div_six]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [Real.pi_pos]) hx.2 hx.1

private theorem cosine_nonnegative {x : ℝ} (hx : x ∈ Icc (Real.pi/6) (Real.pi/2)) :
    0 ≤ Real.cos x :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith only [Real.pi_pos,hx.1]) hx.2

theorem tail_curvature_nonnegative (k : ℕ) (hk : 14 ≤ k) {x : ℝ}
    (hx : x ∈ Icc (Real.pi/6) (Real.pi/2)) : 0 ≤ angularCurvature k x := by
  have hs := pow_le_pow_left₀ (by norm_num) (sine_lower hx) 2
  have hkR : (14:ℝ) ≤ k := by exact_mod_cast hk
  have h := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k)
  unfold angularCurvature
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (cosine_nonnegative hx) _))
    (by linarith only [h,hkR])

theorem tail_pair_curvature (k : ℕ) (hk : 14 ≤ k) {x y : ℝ}
    (hx : x ∈ Icc (Real.pi/6) (Real.pi/2)) (hy : y ∈ Icc (Real.pi/6) (Real.pi/2))
    (hxy : x+y ≤ Real.pi/2) :
    angularCurvature k (x+y) ≤ (1/2)*angularCurvature k x := by
  have hxx : x+y ∈ Icc (Real.pi/6) (Real.pi/2) :=
    ⟨by linarith only [hx.1,hy.1,Real.pi_pos],hxy⟩
  have hcx := cosine_nonnegative hx
  have hcxy := cosine_nonnegative hxx
  have hy₀ : (0:ℝ) ≤ Real.pi/6 := by positivity
  have hcy := Real.cos_le_cos_of_nonneg_of_le_pi hy₀ (hy.2.trans (by linarith only [Real.pi_pos])) hy.1
  have hc6 : Real.cos (Real.pi/6) ≤ (7:ℝ)/8 := by
    have h0 := cosine_nonnegative (show Real.pi/6 ∈ Icc (Real.pi/6) (Real.pi/2) from
      ⟨le_rfl,by linarith only [Real.pi_pos]⟩)
    have h := Real.sqrt_le_sqrt (show Real.cos (Real.pi/6)^2 ≤ ((7:ℝ)/8)^2 by
      rw [Real.sq_cos_pi_div_six]; norm_num)
    simpa only [Real.sqrt_sq h0,Real.sqrt_sq (by norm_num : (0:ℝ)≤7/8)] using h
  have hp := mul_le_mul (sine_lower hx) (sine_lower hy) (by norm_num)
    (by linarith only [sine_lower hx])
  have hC : Real.cos (x+y) ≤ (2/3)*Real.cos x := by
    rw [Real.cos_add]
    have hT := mul_le_mul_of_nonneg_left (hcy.trans hc6) hcx
    linarith only [hT,hp,Real.cos_le_one x]
  have hP := pow_le_pow_left₀ hcxy hC (k-2)
  rw [mul_pow] at hP
  have hd : ((2:ℝ)/3)^(k-2) ≤ 1/12 :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤2/3) (by norm_num)
      (show 12 ≤ k-2 by omega)).trans (by norm_num)
  have hpow := hP.trans (mul_le_mul_of_nonneg_right hd (pow_nonneg hcx _))
  have hs := pow_le_pow_left₀ (by norm_num) (sine_lower hx) 2
  have hkR : (14:ℝ) ≤ k := by exact_mod_cast hk
  have hb : (k:ℝ)/6 ≤ (k:ℝ)*Real.sin x^2-1 := by
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k),hkR]
  have hA : (k:ℝ)*Real.sin (x+y)^2-1 ≤ (k:ℝ) := by
    have hU : Real.sin (x+y)^2 ≤ 1 := by
      linarith only [Real.sin_sq_add_cos_sq (x+y),sq_nonneg (Real.cos (x+y))]
    linarith only [mul_le_of_le_one_right (Nat.cast_nonneg k) hU]
  unfold angularCurvature
  calc
    _ ≤ (k:ℝ)*((1/12)*Real.cos x^(k-2))*(k:ℝ) := by
      have h₁ := mul_le_mul_of_nonneg_left hA (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hcxy (k-2)))
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg k))
        (Nat.cast_nonneg k)
      exact h₁.trans h₂
    _ = (1/2)*((k:ℝ)*Real.cos x^(k-2)*((k:ℝ)/6)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hcx _))) (by norm_num)

private theorem curve_positive (k : ℕ) (hk : 14 ≤ k)
    (g : Fin 5 → ℝ) (hg : ∀ i, g i ∈ Icc (Real.pi/6) (Real.pi/2))
    (hp : ∀ i, g i+g (i+1) ≤ Real.pi/2) (v : Fin 5 → ℝ) :
    0 ≤ 2*(∑ i, angularCurvature k (g i)*v i^2) -
      ∑ i, angularCurvature k (g i+g (i+1))*(v i+v (i+1))^2 := by
  have hlocal (i : Fin 5) :
      angularCurvature k (g i+g (i+1))*(v i+v (i+1))^2 ≤
      angularCurvature k (g i)*v i^2+angularCurvature k (g (i+1))*v (i+1)^2 := by
    have hzero : 0 ≤ angularCurvature k (g i+g (i+1)) := tail_curvature_nonnegative k hk
      ⟨by linarith only [(hg i).1,(hg (i+1)).1,Real.pi_pos],hp i⟩
    have h₁ := tail_pair_curvature k hk (hg i) (hg (i+1)) (hp i)
    have h₂ := tail_pair_curvature k hk (hg (i+1)) (hg i) (by rw [add_comm]; exact hp i)
    rw [add_comm (g (i+1)) (g i)] at h₂
    nlinarith only [
      mul_le_mul_of_nonneg_left (show (v i+v (i+1))^2 ≤ 2*(v i^2+v (i+1)^2) by
        nlinarith only [sq_nonneg (v i-v (i+1))]) hzero,
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg (v i)),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg (v (i+1)))]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlocal i
  rw [Finset.sum_add_distrib,five_sum_next (fun i => angularCurvature k (g i)*v i^2)] at hs
  linarith only [hs]

theorem tail_separated_gap_means (k : ℕ) (hk : 14 ≤ k) (g : Fin 5 → ℝ)
    (hg : ∀ i, Real.pi/6 ≤ g i) (hsum : ∑ i,g i = Real.pi) :
    pentagonCos^k ≤ gapMean k g ∧ pentagonCosTwo^k ≤ pairMean k g ∧
    pairMean k g-pentagonCosTwo^k ≤ 2*(gapMean k g-pentagonCos^k) := by
  obtain ⟨hr,hs⟩ := five_gaps_ranges g hsum _ hg
  have hπ1 : Real.pi-4*(Real.pi/6) ≤ Real.pi/2 := by linarith only [Real.pi_pos]
  have hπ2 : Real.pi-3*(Real.pi/6) ≤ Real.pi/2 := by linarith
  have hm : ∑ i,g i = 5*sixMean := by rw [hsum]; unfold sixMean; ring
  have h₁ : angularPower k sixMean ≤ gapMean k g := by
    have hres (i : Fin 5) : 0 ≤ angularResidual k (g i) sixMean := by
      have hh := angular_quadratic_lower_of_curvature k (by omega) (A := 0)
        (show sixMean ∈ Icc (Real.pi/6) (Real.pi/2) from by
          unfold sixMean; exact ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩)
        (fun x hx => by simpa using tail_curvature_nonnegative k hk hx) _ ⟨hg i,(hr i).2.trans hπ1⟩
      simpa using hh
    have h := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hres i
    rw [five_residual_sum k g hm] at h
    linarith only [h]
  have h₂ : angularPower k (2*sixMean) ≤ pairMean k g := by
    have hres (i : Fin 5) : 0 ≤ angularResidual k (g i+g (i+1)) (2*sixMean) := by
      have hh := angular_quadratic_lower_of_curvature k (by omega) (A := 0)
        (show 2*sixMean ∈ Icc (Real.pi/6) (Real.pi/2) from by
          unfold sixMean; exact ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩)
        (fun x hx => by simpa using tail_curvature_nonnegative k hk hx) _
        ⟨by linarith only [(hs i).1,Real.pi_pos],(hs i).2.trans hπ2⟩
      simpa using hh
    have h := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hres i
    rw [five_pair_residual_sum k g hm] at h
    linarith only [h]
  refine ⟨h₁,h₂,?_⟩
  let v : Fin 5 → ℝ := fun i => g i-sixMean
  let p (t : ℝ) (i : Fin 5) := sixMean+t*v i
  let pair (t : ℝ) (i : Fin 5) := p t i + p t (i+1)
  let H (t : ℝ) := 2*(∑ i,angularPower k (p t i))-∑ i,angularPower k (pair t i)
  let H' (t : ℝ) := 2*(∑ i,angularSlope k (p t i)*v i)-
    ∑ i,angularSlope k (pair t i)*(v i+v (i+1))
  let H'' (t : ℝ) := 2*(∑ i,angularCurvature k (p t i)*v i^2)-
    ∑ i,angularCurvature k (pair t i)*(v i+v (i+1))^2
  have hP (t : ℝ) (i : Fin 5) : HasDerivAt (fun z => p z i) (v i) t := by
    simpa [p] using ((hasDerivAt_id t).mul_const (v i)).const_add sixMean
  have hPP (t : ℝ) (i : Fin 5) : HasDerivAt (fun z => pair z i) (v i+v (i+1)) t :=
    (hP t i).add (hP t (i+1))
  have hd (t : ℝ) : HasDerivAt H (H' t) t := by
    exact ((HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
      (angular_deriv k (p t i)).comp t (hP t i)).const_mul 2).sub
      (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
        (angular_deriv k (pair t i)).comp t (hPP t i))
  have hdd (t : ℝ) : HasDerivAt H' (H'' t) t := by
    convert ((HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
      ((angular_second k (by omega) (p t i)).comp t (hP t i)).mul_const (v i)).const_mul 2).sub
      (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
        ((angular_second k (by omega) (pair t i)).comp t (hPP t i)).mul_const (v i+v (i+1))) using 1
    · rfl
    · simp only [H'',pow_two,mul_assoc]
  have hmid : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ H'' t := by
    intro t ht
    have hp₀ (i : Fin 5) : Real.pi/6 ≤ p t i := by
      have h1 : Real.pi/6 ≤ sixMean := by unfold sixMean; linarith only [Real.pi_pos]
      dsimp [p,v]
      nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr (hg i)),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h1)]
    have hsumP : ∑ i,p t i = Real.pi := by
      have he : ∑ i,v i = 0 := by simp [v,Finset.sum_sub_distrib,hm,nsmul_eq_mul]
      simp [p,Finset.sum_add_distrib,← Finset.mul_sum,he,nsmul_eq_mul]
      unfold sixMean
      ring
    obtain ⟨h1,h2⟩ := five_gaps_ranges (p t) hsumP _ hp₀
    exact curve_positive k hk (p t) (fun i => ⟨hp₀ i,(h1 i).2.trans hπ1⟩)
      (fun i => (h2 i).2.trans hπ2) v
  have h0 : H' 0 = 0 := by
    have he : ∑ i,v i = 0 := by simp [v,Finset.sum_sub_distrib,hm,nsmul_eq_mul]
    simp only [H',p,pair,zero_mul,add_zero,← Finset.mul_sum,Finset.sum_add_distrib,five_sum_next,he,mul_zero,sub_zero]
  have hmon : MonotoneOn H' (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hdd t).continuousAt.continuousWithinAt)
      (fun t _ => (hdd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hdd t).deriv]
    exact hmid t (interior_subset ht)
  have hmonH : MonotoneOn H (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t).deriv,← h0]
    exact hmon (by norm_num) (interior_subset ht) (interior_subset ht).1
  have hh := hmonH (show (0:ℝ) ∈ Icc 0 1 by norm_num)
    (show (1:ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)
  have hp0 (i : Fin 5) : p 0 i = sixMean := by simp [p]
  have hp1 (i : Fin 5) : p 1 i = g i := by simp [p,v]
  unfold H pair at hh
  simp only [hp0,hp1,← two_mul sixMean] at hh
  simp only [gapMean,pairMean,fiveGapPowers,fivePairPowers,← angularPower.eq_def]
  change (∑ i,angularPower k (g i+g (i+1)))/5-angularPower k (2*sixMean) ≤
    2*((∑ i,angularPower k (g i))/5-angularPower k sixMean)
  norm_num [nsmul_eq_mul] at hh
  linarith only [hh]

end EB93
