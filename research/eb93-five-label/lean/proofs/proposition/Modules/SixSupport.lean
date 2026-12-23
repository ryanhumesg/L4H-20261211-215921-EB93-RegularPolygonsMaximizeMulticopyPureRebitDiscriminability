import SixAngularBounds

open Matrix BigOperators

namespace EB93

private noncomputable def sixA0 := pentagonCos^6
private noncomputable def sixB0 := pentagonCosTwo^6
private noncomputable def r0 (a b : ℝ) := 1+2*a+2*b
private noncomputable def r1 (a b : ℝ) := 1+2*pentagonCosTwo*a-2*pentagonCos*b
private noncomputable def r2 (a b : ℝ) := 1-2*pentagonCos*a+2*pentagonCosTwo*b

private theorem sixSpectrum :
    r0 sixA0 sixB0 = 25/16 ∧ r1 sixA0 sixB0 = 75/64 ∧ r2 sixA0 sixB0 = 35/64 := by
  let s := Real.sqrt 5
  have h2 : s^2=5 := Real.sq_sqrt (by norm_num)
  have h4 : s^4=25 := by
    calc _ = (s^2)^2 := by ring
         _ = _ := by rw [h2]; norm_num
  have h6 : s^6=125 := by
    calc _ = s^4*s^2 := by ring
         _ = _ := by rw [h4,h2]; norm_num
  unfold r0 r1 r2 sixA0 sixB0
  rw [pentagonCos_eq,pentagonCosTwo_eq]
  refine ⟨?_, ?_, ?_⟩ <;> ring_nf <;>
    simp only [← show s=Real.sqrt 5 from rfl,h2,h4,h6] <;> ring

private theorem sixSqrtSpectrum :
    Real.sqrt (r0 sixA0 sixB0) = 5/4 ∧ Real.sqrt (r1 sixA0 sixB0) = 5*Real.sqrt 3/8 ∧
      Real.sqrt (r2 sixA0 sixB0) = Real.sqrt 35/8 := by
  rw [sixSpectrum.1,sixSpectrum.2.1,sixSpectrum.2.2]
  constructor
  · exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  constructor
  · apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  · apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤35)]

private theorem six_reference_eq :
    fiveReferenceTrace 6 = fiveTraceRoot 1 sixA0 sixB0 := by
  unfold fiveReferenceTrace
  rw [show fiveParity 6 = 1 by norm_num [fiveParity]]
  rfl

theorem six_reference_value :
    fiveReferenceTrace 6 / 5 = (5+5*Real.sqrt 3+Real.sqrt 35)/20 := by
  rw [six_reference_eq]
  have h0 : 0 ≤ r0 sixA0 sixB0 := by rw [sixSpectrum.1]; norm_num
  have h1 : 0 ≤ r1 sixA0 sixB0 := by rw [sixSpectrum.2.1]; norm_num
  have h2 : 0 ≤ r2 sixA0 sixB0 := by rw [sixSpectrum.2.2]; norm_num
  rw [five_even_sqrt_trace _ _ h0 h1 h2]
  change (Real.sqrt (r0 sixA0 sixB0) + 2*Real.sqrt (r1 sixA0 sixB0) +
    2*Real.sqrt (r2 sixA0 sixB0))/5 = _
  rw [sixSqrtSpectrum.1,sixSqrtSpectrum.2.1,sixSqrtSpectrum.2.2]
  ring

private noncomputable def sixTanA :=
  4/5+16*pentagonCosTwo/(5*Real.sqrt 3)-16*pentagonCos/Real.sqrt 35
private noncomputable def sixTanB :=
  4/5-16*pentagonCos/(5*Real.sqrt 3)+16*pentagonCosTwo/Real.sqrt 35

private theorem six_root_bounds :
    (1732:ℝ)/1000 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1733/1000 ∧
    (5916:ℝ)/1000 ≤ Real.sqrt 35 ∧ Real.sqrt 35 ≤ 5917/1000 := by
  exact ⟨(Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num),
    Real.sqrt_le_iff.2 ⟨by norm_num,by norm_num⟩,
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num),
    Real.sqrt_le_iff.2 ⟨by norm_num,by norm_num⟩⟩

private theorem div_box {n d nl nu dl du : ℝ}
    (hl : nl ≤ n) (hu : n ≤ nu) (h0 : 0 ≤ nl)
    (hdl : dl ≤ d) (hdu : d ≤ du) (hd : 0 < dl) :
    nl/du ≤ n/d ∧ n/d ≤ nu/dl := by
  have hdp : 0 < d := hd.trans_le hdl
  have hdup : 0 < du := hdp.trans_le hdu
  exact ⟨(div_le_div_iff₀ hdup hdp).2 (mul_le_mul hl hdu hdp.le (h0.trans hl)),
    (div_le_div_iff₀ hdp hd).2 (mul_le_mul hu hdl hd.le (h0.trans (hl.trans hu)))⟩

theorem six_tangent_signs :
    sixTanA < 0 ∧ 0 < sixTanB ∧ (11/50)*sixTanA+sixTanB < 0 := by
  obtain ⟨hcL,hcU,hdL,hdU⟩ := sixCosBounds
  obtain ⟨h3L,h3U,h35L,h35U⟩ := six_root_bounds
  have h1 := div_box
    (show (16:ℝ)*(30901/100000) ≤ 16*pentagonCosTwo by linarith only [hdL])
    (show 16*pentagonCosTwo ≤ (16:ℝ)*(30902/100000) by linarith only [hdU])
    (by norm_num) (show (5:ℝ)*(1732/1000) ≤ 5*Real.sqrt 3 by linarith only [h3L])
    (show 5*Real.sqrt 3 ≤ (5:ℝ)*(1733/1000) by linarith only [h3U]) (by norm_num)
  have h2 := div_box
    (show (16:ℝ)*(80901/100000) ≤ 16*pentagonCos by linarith only [hcL])
    (show 16*pentagonCos ≤ (16:ℝ)*(80902/100000) by linarith only [hcU])
    (by norm_num) h35L h35U (by norm_num)
  have h3 := div_box
    (show (16:ℝ)*(80901/100000) ≤ 16*pentagonCos by linarith only [hcL])
    (show 16*pentagonCos ≤ (16:ℝ)*(80902/100000) by linarith only [hcU])
    (by norm_num) (show (5:ℝ)*(1732/1000) ≤ 5*Real.sqrt 3 by linarith only [h3L])
    (show 5*Real.sqrt 3 ≤ (5:ℝ)*(1733/1000) by linarith only [h3U]) (by norm_num)
  have h4 := div_box
    (show (16:ℝ)*(30901/100000) ≤ 16*pentagonCosTwo by linarith only [hdL])
    (show 16*pentagonCosTwo ≤ (16:ℝ)*(30902/100000) by linarith only [hdU])
    (by norm_num) h35L h35U (by norm_num)
  unfold sixTanA sixTanB
  exact ⟨by linarith only [h1.2,h2.1],by linarith only [h3.2,h4.1],
    by linarith only [h1.2,h2.1,h3.1,h4.2]⟩

private theorem sqrt_support {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.sqrt x - Real.sqrt y ≤ (x-y)/(2*Real.sqrt y) := by
  rw [le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 hy))]
  nlinarith only [sq_nonneg (Real.sqrt x-Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy.le]

theorem six_trace_bound (a b : ℝ) (h0 : 0 ≤ r0 a b) (h1 : 0 ≤ r1 a b) (h2 : 0 ≤ r2 a b)
    (ha : sixA0 ≤ a) (hab : (11/50)*(b-sixB0) ≤ a-sixA0) :
    fiveTraceRoot 1 a b ≤ fiveReferenceTrace 6 := by
  have hr0 := sqrt_support h0 (show 0 < r0 sixA0 sixB0 by rw [sixSpectrum.1]; norm_num)
  have hr1 := sqrt_support h1 (show 0 < r1 sixA0 sixB0 by rw [sixSpectrum.2.1]; norm_num)
  have hr2 := sqrt_support h2 (show 0 < r2 sixA0 sixB0 by rw [sixSpectrum.2.2]; norm_num)
  rw [six_reference_eq, five_even_sqrt_trace a b h0 h1 h2]
  rw [five_even_sqrt_trace sixA0 sixB0 (by change 0 ≤ r0 sixA0 sixB0; rw [sixSpectrum.1]; norm_num)
    (by change 0 ≤ r1 sixA0 sixB0; rw [sixSpectrum.2.1]; norm_num)
    (by change 0 ≤ r2 sixA0 sixB0; rw [sixSpectrum.2.2]; norm_num)]
  change Real.sqrt (r0 a b)+2*Real.sqrt (r1 a b)+2*Real.sqrt (r2 a b) ≤
    Real.sqrt (r0 sixA0 sixB0)+2*Real.sqrt (r1 sixA0 sixB0)+2*Real.sqrt (r2 sixA0 sixB0)
  have h := add_le_add (add_le_add hr0 (mul_le_mul_of_nonneg_left hr1 (by norm_num : (0:ℝ)≤2)))
    (mul_le_mul_of_nonneg_left hr2 (by norm_num : (0:ℝ)≤2))
  have he : (r0 a b-r0 sixA0 sixB0)/(2*Real.sqrt (r0 sixA0 sixB0))+
      2*((r1 a b-r1 sixA0 sixB0)/(2*Real.sqrt (r1 sixA0 sixB0)))+
      2*((r2 a b-r2 sixA0 sixB0)/(2*Real.sqrt (r2 sixA0 sixB0))) =
      sixTanA*(a-sixA0)+sixTanB*(b-sixB0) := by
    rw [sixSqrtSpectrum.1,sixSqrtSpectrum.2.1,sixSqrtSpectrum.2.2]
    unfold r0 r1 r2 sixTanA sixTanB
    ring
  rw [he] at h
  obtain ⟨hA,hB,hAB⟩ := six_tangent_signs
  have hl : sixTanA*(a-sixA0)+sixTanB*(b-sixB0) ≤ 0 := by
    have hm := mul_le_mul_of_nonpos_left hab hA.le
    by_cases hb : b ≤ sixB0
    · exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hA.le (sub_nonneg.mpr ha))
        (mul_nonpos_of_nonneg_of_nonpos hB.le (sub_nonpos.mpr hb))
    · have hn := mul_nonpos_of_nonpos_of_nonneg hAB.le (sub_nonneg.mpr (le_of_not_ge hb))
      linarith only [hm,hn]
  linarith only [h.trans hl]

theorem six_close_pair : FiveClosePairBound 6 (39/100) := by
  intro t ht htl
  have hz := cosine_taylor_lower (show (0:ℝ) ≤ 39/100 by norm_num)
  have hc : (9249:ℝ)/10000 ≤ Real.cos t := ((by norm_num :
    (9249:ℝ)/10000 ≤ 1-(39/100)^2/2+(39/100)^4/24-(39/100)^6/720).trans hz).trans
    (Real.cos_le_cos_of_nonneg_of_le_pi ht (by linarith only [Real.pi_gt_d20]) htl)
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9249/10000) hc 12
  have hh : ((9249:ℝ)/10000)^12 ≤ (Real.cos t ^ 6)^2 := by
    rwa [← pow_mul, show 6*2=12 by decide]
  have hu : Real.sqrt (1-(Real.cos t ^ 6)^2) ≤ (781:ℝ)/1000 := by
    apply Real.sqrt_le_iff.2
    exact ⟨by norm_num, by nlinarith only [hh]⟩
  obtain ⟨h3,_,h35,_⟩ := six_root_bounds
  have hlo : (5+5*((1732:ℝ)/1000)+5916/1000)/20 ≤ (5+5*Real.sqrt 3+Real.sqrt 35)/20 := by
    linarith only [h3,h35]
  have hreg := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (5+5*(1732/1000)+5916/1000)/20) hlo 2
  rw [six_reference_value]
  nlinarith only [hu,hreg]

end EB93
