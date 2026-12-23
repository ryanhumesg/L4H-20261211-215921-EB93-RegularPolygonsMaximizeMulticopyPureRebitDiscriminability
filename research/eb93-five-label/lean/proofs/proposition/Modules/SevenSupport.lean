import SevenResidual
import SixSupport

open Matrix BigOperators

namespace EB93

private noncomputable def a0 := pentagonCos^7
private noncomputable def b0 := pentagonCosTwo^7
private noncomputable def r0 (a b : ℝ) := 1-2*a+2*b
private noncomputable def r1 (a b : ℝ) := 1-2*pentagonCosTwo*a-2*pentagonCos*b
private noncomputable def r2 (a b : ℝ) := 1+2*pentagonCos*a+2*pentagonCosTwo*b

private theorem spectrum_exact :
    r0 a0 b0 = 35/64 ∧ r1 a0 b0 = 55/64 ∧ r2 a0 b0 = 175/128 := by
  let s := Real.sqrt 5
  have h2 : s^2=5 := Real.sq_sqrt (by norm_num)
  have h4 : s^4=25 := by
    calc _ = (s^2)^2 := by ring
         _ = _ := by rw [h2]; norm_num
  have h6 : s^6=125 := by
    calc _ = s^4*s^2 := by ring
         _ = _ := by rw [h4,h2]; norm_num
  have h8 : s^8=625 := by
    calc _ = (s^4)^2 := by ring
         _ = _ := by rw [h4]; norm_num
  unfold r0 r1 r2 a0 b0
  rw [pentagonCos_eq,pentagonCosTwo_eq]
  refine ⟨?_, ?_, ?_⟩ <;> ring_nf <;>
    simp only [← show s=Real.sqrt 5 from rfl,h2,h4,h6,h8] <;> ring

private theorem roots_exact :
    Real.sqrt (r0 a0 b0) = Real.sqrt 35/8 ∧ Real.sqrt (r1 a0 b0) = Real.sqrt 55/8 ∧
      Real.sqrt (r2 a0 b0) = 5*Real.sqrt 14/16 := by
  rw [spectrum_exact.1,spectrum_exact.2.1,spectrum_exact.2.2]
  constructor
  · apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤35)]
  constructor
  · apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤55)]
  · apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤14)]

private theorem seven_reference_eq : fiveReferenceTrace 7 = fiveTraceRoot (-1) a0 b0 := by
  unfold fiveReferenceTrace
  rw [show fiveParity 7 = -1 by norm_num [fiveParity]]
  rfl

private theorem ref0 : 0 ≤ r0 a0 b0 := by rw [spectrum_exact.1]; norm_num
private theorem ref1 : 0 ≤ r1 a0 b0 := by rw [spectrum_exact.2.1]; norm_num
private theorem ref2 : 0 ≤ r2 a0 b0 := by rw [spectrum_exact.2.2]; norm_num

theorem seven_reference_value :
    fiveReferenceTrace 7 / 5 = (5*Real.sqrt 14+2*Real.sqrt 55+Real.sqrt 35)/40 := by
  rw [seven_reference_eq, five_odd_sqrt_trace _ _ ref0 ref1 ref2]
  change (Real.sqrt (r0 a0 b0) + 2*Real.sqrt (r1 a0 b0) + 2*Real.sqrt (r2 a0 b0))/5 = _
  rw [roots_exact.1,roots_exact.2.1,roots_exact.2.2]
  ring

private noncomputable def sevenTanA :=
  -(8/Real.sqrt 35)-16*pentagonCosTwo/Real.sqrt 55+32*pentagonCos/(5*Real.sqrt 14)
private noncomputable def sevenTanB :=
  8/Real.sqrt 35-16*pentagonCos/Real.sqrt 55+32*pentagonCosTwo/(5*Real.sqrt 14)

private theorem root_bounds :
    (37416:ℝ)/10000 ≤ Real.sqrt 14 ∧ Real.sqrt 14 ≤ 37417/10000 ∧
    (59160:ℝ)/10000 ≤ Real.sqrt 35 ∧ Real.sqrt 35 ≤ 59161/10000 ∧
    (74161:ℝ)/10000 ≤ Real.sqrt 55 ∧ Real.sqrt 55 ≤ 74162/10000 := by
  exact ⟨(Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num),
    Real.sqrt_le_iff.2 ⟨by norm_num,by norm_num⟩,
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num),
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

theorem seven_tangent_signs :
    sevenTanA < 0 ∧ 0 < sevenTanB ∧ (11/50)*sevenTanA+sevenTanB < 0 := by
  obtain ⟨hcL,hcU,hdL,hdU⟩ := sixCosBounds
  obtain ⟨h14L,h14U,h35L,h35U,h55L,h55U⟩ := root_bounds
  have h0 := div_box (le_rfl : (8:ℝ)≤8) le_rfl (by norm_num) h35L h35U (by norm_num)
  have h1 := div_box
    (show (16:ℝ)*(30901/100000) ≤ 16*pentagonCosTwo by linarith only [hdL])
    (show 16*pentagonCosTwo ≤ (16:ℝ)*(30902/100000) by linarith only [hdU])
    (by norm_num) h55L h55U (by norm_num)
  have h2 := div_box
    (show (16:ℝ)*(80901/100000) ≤ 16*pentagonCos by linarith only [hcL])
    (show 16*pentagonCos ≤ (16:ℝ)*(80902/100000) by linarith only [hcU])
    (by norm_num) h55L h55U (by norm_num)
  have h3 := div_box
    (show (32:ℝ)*(80901/100000) ≤ 32*pentagonCos by linarith only [hcL])
    (show 32*pentagonCos ≤ (32:ℝ)*(80902/100000) by linarith only [hcU])
    (by norm_num) (show (5:ℝ)*(37416/10000) ≤ 5*Real.sqrt 14 by linarith only [h14L])
    (show 5*Real.sqrt 14 ≤ (5:ℝ)*(37417/10000) by linarith only [h14U]) (by norm_num)
  have h4 := div_box
    (show (32:ℝ)*(30901/100000) ≤ 32*pentagonCosTwo by linarith only [hdL])
    (show 32*pentagonCosTwo ≤ (32:ℝ)*(30902/100000) by linarith only [hdU])
    (by norm_num) (show (5:ℝ)*(37416/10000) ≤ 5*Real.sqrt 14 by linarith only [h14L])
    (show 5*Real.sqrt 14 ≤ (5:ℝ)*(37417/10000) by linarith only [h14U]) (by norm_num)
  unfold sevenTanA sevenTanB
  exact ⟨by linarith only [h0.1,h1.1,h3.2],by linarith only [h0.1,h2.2,h4.1],
    by linarith only [h0.1,h0.2,h1.1,h2.1,h3.2,h4.2]⟩
private theorem sqrt_support {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.sqrt x - Real.sqrt y ≤ (x-y)/(2*Real.sqrt y) := by
  rw [le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 hy))]
  nlinarith only [sq_nonneg (Real.sqrt x-Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy.le]

theorem seven_trace_bound (a b : ℝ) (h0 : 0 ≤ r0 a b) (h1 : 0 ≤ r1 a b) (h2 : 0 ≤ r2 a b)
    (ha : a0 ≤ a) (hab : (11/50)*(b-b0) ≤ a-a0) :
    fiveTraceRoot (-1) a b ≤ fiveReferenceTrace 7 := by
  have hr0 := sqrt_support h0 (show 0 < r0 a0 b0 by rw [spectrum_exact.1]; norm_num)
  have hr1 := sqrt_support h1 (show 0 < r1 a0 b0 by rw [spectrum_exact.2.1]; norm_num)
  have hr2 := sqrt_support h2 (show 0 < r2 a0 b0 by rw [spectrum_exact.2.2]; norm_num)
  rw [seven_reference_eq, five_odd_sqrt_trace a b h0 h1 h2]
  rw [five_odd_sqrt_trace a0 b0 (by change 0 ≤ r0 a0 b0; rw [spectrum_exact.1]; norm_num)
    (by change 0 ≤ r1 a0 b0; rw [spectrum_exact.2.1]; norm_num)
    (by change 0 ≤ r2 a0 b0; rw [spectrum_exact.2.2]; norm_num)]
  change Real.sqrt (r0 a b)+2*Real.sqrt (r1 a b)+2*Real.sqrt (r2 a b) ≤
    Real.sqrt (r0 a0 b0)+2*Real.sqrt (r1 a0 b0)+2*Real.sqrt (r2 a0 b0)
  have h := add_le_add (add_le_add hr0 (mul_le_mul_of_nonneg_left hr1 (by norm_num : (0:ℝ)≤2)))
    (mul_le_mul_of_nonneg_left hr2 (by norm_num : (0:ℝ)≤2))
  have he : (r0 a b-r0 a0 b0)/(2*Real.sqrt (r0 a0 b0))+
      2*((r1 a b-r1 a0 b0)/(2*Real.sqrt (r1 a0 b0)))+
      2*((r2 a b-r2 a0 b0)/(2*Real.sqrt (r2 a0 b0))) =
      sevenTanA*(a-a0)+sevenTanB*(b-b0) := by
    rw [roots_exact.1,roots_exact.2.1,roots_exact.2.2]
    unfold r0 r1 r2 sevenTanA sevenTanB
    ring
  rw [he] at h
  obtain ⟨hA,hB,hAB⟩ := seven_tangent_signs
  have hl : sevenTanA*(a-a0)+sevenTanB*(b-b0) ≤ 0 := by
    have hm := mul_le_mul_of_nonpos_left hab hA.le
    by_cases hb : b ≤ b0
    · exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hA.le (sub_nonneg.mpr ha))
        (mul_nonpos_of_nonneg_of_nonpos hB.le (sub_nonpos.mpr hb))
    · have hn := mul_nonpos_of_nonpos_of_nonneg hAB.le (sub_nonneg.mpr (le_of_not_ge hb))
      linarith only [hm,hn]
  linarith only [h.trans hl]

theorem seven_close_pair : FiveClosePairBound 7 (2/5) := by
  intro t ht htl
  have hz := cosine_taylor_lower (show (0:ℝ) ≤ 2/5 by norm_num)
  have hc : (921:ℝ)/1000 ≤ Real.cos t := ((by norm_num :
    (921:ℝ)/1000 ≤ 1-(2/5)^2/2+(2/5)^4/24-(2/5)^6/720).trans hz).trans
    (Real.cos_le_cos_of_nonneg_of_le_pi ht (by linarith only [Real.pi_gt_d20]) htl)
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 921/1000) hc 14
  have hh : ((921:ℝ)/1000)^14 ≤ (Real.cos t ^ 7)^2 := by
    rwa [← pow_mul, show 7*2=14 by decide]
  have hu : Real.sqrt (1-(Real.cos t ^ 7)^2) ≤ (828:ℝ)/1000 := by
    apply Real.sqrt_le_iff.2
    exact ⟨by norm_num, by nlinarith only [hh]⟩
  obtain ⟨h14,_,h35,_,h55,_⟩ := root_bounds
  have hlo : (5*((37416:ℝ)/10000)+2*(74161/10000)+59160/10000)/40 ≤
      (5*Real.sqrt 14+2*Real.sqrt 55+Real.sqrt 35)/40 := by linarith only [h14,h35,h55]
  have hreg := pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ (5*(37416/10000)+2*(74161/10000)+59160/10000)/40) hlo 2
  rw [seven_reference_value]
  nlinarith only [hu,hreg]

end EB93
