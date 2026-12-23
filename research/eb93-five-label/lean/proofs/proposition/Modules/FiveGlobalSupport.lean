import GapCalculus

open Set Matrix BigOperators

namespace EB93

private noncomputable def qa (a b : ℝ) := 1+2*pentagonCos*a+2*pentagonCosTwo*b
private noncomputable def qb (a b : ℝ) := 1-2*pentagonCosTwo*a-2*pentagonCos*b
private noncomputable def qc (a b : ℝ) := 1-2*a+2*b
private noncomputable def a0 := pentagonCos^5
private noncomputable def b0 := pentagonCosTwo^5

private theorem at_regular :
    qa a0 b0=25/16 ∧ qb a0 b0=25/32 ∧ qc a0 b0=5/16 := by
  let s := Real.sqrt 5
  have h2 : s^2=5 := Real.sq_sqrt (by norm_num)
  have h4 : s^4=25 := by
    calc _ = (s^2)^2 := by ring
         _ = _ := by rw [h2]; norm_num
  have h6 : s^6=125 := by
    calc _ = s^4*s^2 := by ring
         _ = _ := by rw [h4,h2]; norm_num
  unfold qa qb qc a0 b0
  rw [pentagonCos_eq,pentagonCosTwo_eq]
  refine ⟨?_, ?_, ?_⟩ <;> ring_nf <;> simp only [← show s=Real.sqrt 5 from rfl,h2,h4,h6] <;> ring

private theorem sqrt_support {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.sqrt x - Real.sqrt y ≤ (x-y)/(2*Real.sqrt y) := by
  rw [le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 hy))]
  nlinarith only [sq_nonneg (Real.sqrt x-Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy.le]

private theorem slope_signs :
    let A := 8*pentagonCos/5-8*Real.sqrt 2*pentagonCosTwo/5-4/Real.sqrt 5
    let B := 8*pentagonCosTwo/5-8*Real.sqrt 2*pentagonCos/5+4/Real.sqrt 5
    A < 0 ∧ 0 < B ∧ (2/5)*A+B < 0 := by
  dsimp only
  have h2 : (1414:ℝ)/1000 < Real.sqrt 2 ∧ Real.sqrt 2 < 1415/1000 := by
    constructor
    · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    · exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have h5 : (2236:ℝ)/1000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2237/1000 := by
    constructor
    · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    · exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hc : (809:ℝ)/1000 < pentagonCos ∧ pentagonCos < 81/100 := by
    rw [pentagonCos_eq]; constructor <;> linarith only [h5.1,h5.2]
  have hd : (309:ℝ)/1000 < pentagonCosTwo ∧ pentagonCosTwo < 31/100 := by
    rw [pentagonCosTwo_eq]; constructor <;> linarith only [h5.1,h5.2]
  have hq : (1787:ℝ)/1000 < 4/Real.sqrt 5 ∧ 4/Real.sqrt 5 < 1789/1000 := by
    have hp : 0 < Real.sqrt 5 := by positivity
    constructor
    · rw [lt_div_iff₀ hp]
      linarith only [h5.2]
    · rw [div_lt_iff₀ hp]
      linarith only [h5.1]
  have hp (x y a b : ℝ) (hx : a ≤ x) (hy : b ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a*b ≤ x*y := mul_le_mul hx hy hb (ha.trans hx)
  have hq' (x y a b : ℝ) (hx : x ≤ a) (hy : y ≤ b) (hy₀ : 0 ≤ y)
      (ha : 0 ≤ a) : x*y ≤ a*b := mul_le_mul hx hy hy₀ ha
  have hdl := hp _ _ _ _ h2.1.le hd.1.le (by norm_num) (by norm_num)
  have hcl := hp _ _ _ _ h2.1.le hc.1.le (by norm_num) (by norm_num)
  have hcu := hq' _ _ _ _ h2.2.le hc.2.le (by linarith only [hc.1]) (by norm_num)
  exact ⟨by linarith only [hc.2,hdl,hq.1],
    by linarith only [hd.1,hcu,hq.1],
    by linarith only [hc.2,hd.2,hdl,hcl,hq.2]⟩

theorem five_trace_le_of_signed_gap_means {a b : ℝ}
    (ha : a0 ≤ a) (hab : (2/5)*(b-b0) ≤ a-a0)
    (hqa : 0 ≤ qa a b) (hqb : 0 ≤ qb a b) (hqc : 0 ≤ qc a b) :
    fiveTraceRoot (-1) a b ≤ fiveReferenceTrace 5 := by
  obtain ⟨hA,hB,hAB⟩ := slope_signs
  let A := 8*pentagonCos/5-8*Real.sqrt 2*pentagonCosTwo/5-4/Real.sqrt 5
  let B := 8*pentagonCosTwo/5-8*Real.sqrt 2*pentagonCos/5+4/Real.sqrt 5
  have ht := at_regular
  have hrA : Real.sqrt (qa a0 b0)=5/4 := by
    rw [ht.1]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have hrB : Real.sqrt (qb a0 b0)=5*Real.sqrt 2/8 := by
    rw [ht.2.1]
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hrC : Real.sqrt (qc a0 b0)=Real.sqrt 5/4 := by
    rw [ht.2.2]
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  have h1 := sqrt_support hqa (show 0 < qa a0 b0 by rw [ht.1]; norm_num)
  have h2 := sqrt_support hqb (show 0 < qb a0 b0 by rw [ht.2.1]; norm_num)
  have h3 := sqrt_support hqc (show 0 < qc a0 b0 by rw [ht.2.2]; norm_num)
  have hsum : 2*(Real.sqrt (qa a b)-Real.sqrt (qa a0 b0))+
      2*(Real.sqrt (qb a b)-Real.sqrt (qb a0 b0))+
      (Real.sqrt (qc a b)-Real.sqrt (qc a0 b0)) ≤ A*(a-a0)+B*(b-b0) := by
    have h := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤2))
      (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤2))) h3
    refine h.trans_eq ?_
    rw [hrA,hrB,hrC]
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have hs' : Real.sqrt 5 ≠ 0 := by positivity
    dsimp only [A,B,qa,qb,qc]
    field_simp
    ring_nf
    simp only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    ring
  have hlin : A*(a-a0)+B*(b-b0) ≤ 0 := by
    have hm := mul_le_mul_of_nonpos_left hab hA.le
    by_cases hb : b ≤ b0
    · exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hA.le (sub_nonneg.mpr ha))
        (mul_nonpos_of_nonneg_of_nonpos hB.le (sub_nonpos.mpr hb))
    · have hn := mul_nonpos_of_nonpos_of_nonneg hAB.le (sub_nonneg.mpr (le_of_not_ge hb))
      dsimp only [A,B]
      nlinarith only [hm,hn]
  unfold fiveReferenceTrace
  rw [show fiveParity 5 = -1 by norm_num [fiveParity]]
  change fiveTraceRoot (-1) a b ≤ fiveTraceRoot (-1) a0 b0
  rw [five_odd_sqrt_trace a b hqc hqb hqa,
    five_odd_sqrt_trace a0 b0 (by change 0 ≤ qc a0 b0; rw [ht.2.2]; norm_num)
      (by change 0 ≤ qb a0 b0; rw [ht.2.1]; norm_num)
      (by change 0 ≤ qa a0 b0; rw [ht.1]; norm_num)]
  change Real.sqrt (qc a b)+2*Real.sqrt (qb a b)+2*Real.sqrt (qa a b) ≤
    Real.sqrt (qc a0 b0)+2*Real.sqrt (qb a0 b0)+2*Real.sqrt (qa a0 b0)
  linarith only [hsum.trans hlin]

end EB93
