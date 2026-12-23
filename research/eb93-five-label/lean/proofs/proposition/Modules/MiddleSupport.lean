import MiddleResidual
import CopySpectrum

open Matrix BigOperators

namespace EB93

private theorem eig_boxes (k : ℕ) :
    let c := pentagonCos
    let d := pentagonCosTwo
    let cL : ℝ := 80901/100000
    let cU : ℝ := 80902/100000
    let dL : ℝ := 30901/100000
    let dU : ℝ := 30902/100000
    let a := c^k
    let b := d^k
    let aL := cL^k
    let aU := cU^k
    let bL := dL^k
    let bU := dU^k
    (1+2*aL+2*bL ≤ 1+2*a+2*b ∧ 1+2*a+2*b ≤ 1+2*aU+2*bU) ∧
    (1-2*aU+2*bL ≤ 1-2*a+2*b ∧ 1-2*a+2*b ≤ 1-2*aL+2*bU) ∧
    (1+2*dL*aL-2*cU*bU ≤ 1+2*d*a-2*c*b ∧ 1+2*d*a-2*c*b ≤ 1+2*dU*aU-2*cL*bL) ∧
    (1-2*dU*aU-2*cU*bU ≤ 1-2*d*a-2*c*b ∧ 1-2*d*a-2*c*b ≤ 1-2*dL*aL-2*cL*bL) ∧
    (1-2*cU*aU+2*dL*bL ≤ 1-2*c*a+2*d*b ∧ 1-2*c*a+2*d*b ≤ 1-2*cL*aL+2*dU*bU) ∧
    (1+2*cL*aL+2*dL*bL ≤ 1+2*c*a+2*d*b ∧ 1+2*c*a+2*d*b ≤ 1+2*cU*aU+2*dU*bU) := by
  dsimp only
  obtain ⟨hcL,hcU,hdL,hdU⟩ := sixCosBounds
  have hc0 : 0 ≤ pentagonCos := by linarith only [hcL]
  have hd0 : 0 ≤ pentagonCosTwo := by linarith only [hdL]
  have hCa := pow_le_pow_left₀ (by norm_num) hcL k
  have hCA := pow_le_pow_left₀ hc0 hcU k
  have hDb := pow_le_pow_left₀ (by norm_num) hdL k
  have hDB := pow_le_pow_left₀ hd0 hdU k
  have h1 := mul_le_mul hdL hCa (by positivity) hd0
  have h2 := mul_le_mul hdU hCA (by positivity) (by norm_num)
  have h3 := mul_le_mul hcL hDb (by positivity) hc0
  have h4 := mul_le_mul hcU hDB (by positivity) (by norm_num)
  have h5 := mul_le_mul hcL hCa (by positivity) hc0
  have h6 := mul_le_mul hcU hCA (by positivity) (by norm_num)
  have h7 := mul_le_mul hdL hDb (by positivity) hd0
  have h8 := mul_le_mul hdU hDB (by positivity) (by norm_num)
  exact ⟨⟨by linarith only [hCa,hDb],by linarith only [hCA,hDB]⟩,
    ⟨by linarith only [hCA,hDb],by linarith only [hCa,hDB]⟩,
    ⟨by linarith only [h1,h4],by linarith only [h2,h3]⟩,
    ⟨by linarith only [h2,h4],by linarith only [h1,h3]⟩,
    ⟨by linarith only [h6,h7],by linarith only [h5,h8]⟩,
    ⟨by linarith only [h5,h7],by linarith only [h6,h8]⟩⟩

private theorem sqrt_box {x l u lo hi : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hL : lo^2 ≤ l) (hU : u ≤ hi^2) :
    lo ≤ Real.sqrt x ∧ Real.sqrt x ≤ hi :=
  ⟨(Real.le_sqrt hlo ((sq_nonneg _).trans (hL.trans hl))).2 (hL.trans hl),
    Real.sqrt_le_iff.2 ⟨hhi,hu.trans hU⟩⟩

private theorem quotient_box {x l u z a b : ℝ} (hl : l ≤ x) (hu : x ≤ u) (h0 : 0 ≤ l)
    (ha : a ≤ z) (hb : z ≤ b) (hp : 0 < a) :
    l/b ≤ x/z ∧ x/z ≤ u/a := by
  have hz := hp.trans_le ha
  have hb' := hz.trans_le hb
  exact ⟨(div_le_div_iff₀ hb' hz).2 (mul_le_mul hl hb hz.le (h0.trans hl)),
    (div_le_div_iff₀ hz hp).2 (mul_le_mul hu ha hp.le (h0.trans (hl.trans hu)))⟩

private theorem close_from_trace_lower (k : ℕ) {t c s q : ℝ}
    (htπ : t ≤ Real.pi) (hc : c ≤ Real.cos t) (hc₀ : 0 ≤ c)
    (hs : 0 ≤ s) (hsq : 1-(c^k)^2 ≤ s^2)
    (hq : q ≤ fiveReferenceTrace k/5) (hq₀ : 0 ≤ q)
    (hcompare : (4+s)/5 ≤ q^2) :
    FiveClosePairBound k t := by
  intro x hx hxt
  have h := hc.trans (Real.cos_le_cos_of_nonneg_of_le_pi hx htπ hxt)
  have hp := pow_le_pow_left₀ hc₀ h k
  have hp₂ := pow_le_pow_left₀ (pow_nonneg hc₀ _) hp 2
  have hr : Real.sqrt (1-(Real.cos x^k)^2) ≤ s :=
    Real.sqrt_le_iff.2 ⟨hs,by linarith only [hp₂,hsq]⟩
  have hh := pow_le_pow_left₀ hq₀ hq 2
  linarith only [hr,hh,hcompare]


private theorem middle_support_8 :
    (∀ i, 0 < copyEig false (pentagonCos^8) (pentagonCosTwo^8) i) ∧
    copySlopeA false (pentagonCos^8) (pentagonCosTwo^8) < 0 ∧
    0 ≤ copySlopeB false (pentagonCos^8) (pentagonCosTwo^8) ∧
    (1/4)*copySlopeA false (pentagonCos^8) (pentagonCosTwo^8)+
      copySlopeB false (pentagonCos^8) (pentagonCosTwo^8) < 0 ∧
    FiveClosePairBound 8 (middleCut 8) := by
  obtain ⟨e0,_,e2,_,e4,_⟩ := eig_boxes 8
  have hr0 := sqrt_box (lo := 116925/100000) (hi := 116928/100000) e0.1 e0.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr1 := sqrt_box (lo := 105511/100000) (hi := 105513/100000) e2.1 e2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr2 := sqrt_box (lo := 83851/100000) (hi := 83854/100000) e4.1 e4.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha0 := quotient_box (le_rfl : (1:ℝ) ≤ 1) le_rfl (by norm_num) hr0.1 hr0.2 (by norm_num)
  have ha1 := quotient_box sixCosBounds.2.2.1 sixCosBounds.2.2.2 (by norm_num) hr1.1 hr1.2 (by norm_num)
  have ha2 := quotient_box sixCosBounds.1 sixCosBounds.2.1 (by norm_num) hr2.1 hr2.2 (by norm_num)
  have hb1 := quotient_box sixCosBounds.1 sixCosBounds.2.1 (by norm_num) hr1.1 hr1.2 (by norm_num)
  have hb2 := quotient_box sixCosBounds.2.2.1 sixCosBounds.2.2.2 (by norm_num) hr2.1 hr2.2 (by norm_num)
  have he : ∀ i, 0 < copyEig false (pentagonCos^8) (pentagonCosTwo^8) i := by
    intro i
    fin_cases i
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e0.1]
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e2.1]
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e4.1]
  have hval : (495649:ℝ)/500000 ≤ fiveReferenceTrace 8/5 := by
    unfold fiveReferenceTrace
    rw [show fiveParity 8 = copySign false by norm_num [fiveParity,copySign]]
    change _ ≤ fiveTraceRoot (copySign false) (pentagonCos^8) (pentagonCosTwo^8)/5
    rw [copy_trace false _ _ (fun i => (he i).le)]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg] at hr0 hr1 hr2
    linarith only [hr0.1,hr1.1,hr2.1]
  refine ⟨he,?_,?_,?_,?_⟩
  · simp only [copySlopeA,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.2,ha1.2,ha2.1]
  · simp only [copySlopeB,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.1,hb1.2,hb2.1]
  · simp only [copySlopeA,copySlopeB,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.2,ha1.2,ha2.1,hb1.1,hb2.2]
  · apply close_from_trace_lower 8 (c := 90479/100000) (s := 89347/100000) _ _
      (by norm_num) (by norm_num) (by norm_num) hval (by norm_num) (by norm_num)
    · norm_num [middleCut]
      linarith only [Real.pi_pos]
    · have ht : middleCut 8 ≤ (4399:ℝ)/10000 := by
        norm_num [middleCut]
        linarith only [Real.pi_lt_d20]
      exact (by norm_num : (90479:ℝ)/100000 ≤
        1-(4399/10000)^2/2+(4399/10000)^4/24-(4399/10000)^6/720).trans
        ((cosine_taylor_lower (by norm_num)).trans
          (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num [middleCut]; linarith only [Real.pi_pos])
            (by linarith only [Real.pi_gt_d20]) ht))

private theorem middle_support_9 :
    (∀ i, 0 < copyEig true (pentagonCos^9) (pentagonCosTwo^9) i) ∧
    copySlopeA true (pentagonCos^9) (pentagonCosTwo^9) < 0 ∧
    0 ≤ copySlopeB true (pentagonCos^9) (pentagonCosTwo^9) ∧
    (1/4)*copySlopeA true (pentagonCos^9) (pentagonCosTwo^9)+
      copySlopeB true (pentagonCos^9) (pentagonCosTwo^9) < 0 ∧
    FiveClosePairBound 9 (middleCut 9) := by
  obtain ⟨_,e1,_,e3,_,e5⟩ := eig_boxes 9
  have hr0 := sqrt_box (lo := 83851/100000) (hi := 83854/100000) e1.1 e1.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr1 := sqrt_box (lo := 95299/100000) (hi := 95301/100000) e3.1 e3.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr2 := sqrt_box (lo := 111364/100000) (hi := 111367/100000) e5.1 e5.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha0 := quotient_box (le_rfl : (1:ℝ) ≤ 1) le_rfl (by norm_num) hr0.1 hr0.2 (by norm_num)
  have ha1 := quotient_box sixCosBounds.2.2.1 sixCosBounds.2.2.2 (by norm_num) hr1.1 hr1.2 (by norm_num)
  have ha2 := quotient_box sixCosBounds.1 sixCosBounds.2.1 (by norm_num) hr2.1 hr2.2 (by norm_num)
  have hb1 := quotient_box sixCosBounds.1 sixCosBounds.2.1 (by norm_num) hr1.1 hr1.2 (by norm_num)
  have hb2 := quotient_box sixCosBounds.2.2.1 sixCosBounds.2.2.2 (by norm_num) hr2.1 hr2.2 (by norm_num)
  have he : ∀ i, 0 < copyEig true (pentagonCos^9) (pentagonCosTwo^9) i := by
    intro i
    fin_cases i
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e1.1]
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e3.1]
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e5.1]
  have hval : (497177:ℝ)/500000 ≤ fiveReferenceTrace 9/5 := by
    unfold fiveReferenceTrace
    rw [show fiveParity 9 = copySign true by norm_num [fiveParity,copySign]]
    change _ ≤ fiveTraceRoot (copySign true) (pentagonCos^9) (pentagonCosTwo^9)/5
    rw [copy_trace true _ _ (fun i => (he i).le)]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg] at hr0 hr1 hr2
    linarith only [hr0.1,hr1.1,hr2.1]
  refine ⟨he,?_,?_,?_,?_⟩
  · simp only [copySlopeA,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.1,ha1.1,ha2.2]
  · simp only [copySlopeB,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.1,hb1.2,hb2.1]
  · simp only [copySlopeA,copySlopeB,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.1,ha1.1,ha2.2,ha0.2,hb1.1,hb2.2]
  · apply close_from_trace_lower 9 (c := 89097/100000) (s := 93532/100000) _ _
      (by norm_num) (by norm_num) (by norm_num) hval (by norm_num) (by norm_num)
    · norm_num [middleCut]
      linarith only [Real.pi_pos]
    · have ht : middleCut 9 ≤ (4713:ℝ)/10000 := by
        norm_num [middleCut]
        linarith only [Real.pi_lt_d20]
      exact (by norm_num : (89097:ℝ)/100000 ≤
        1-(4713/10000)^2/2+(4713/10000)^4/24-(4713/10000)^6/720).trans
        ((cosine_taylor_lower (by norm_num)).trans
          (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num [middleCut]; linarith only [Real.pi_pos])
            (by linarith only [Real.pi_gt_d20]) ht))

private theorem middle_support_10 :
    (∀ i, 0 < copyEig false (pentagonCos^10) (pentagonCosTwo^10) i) ∧
    copySlopeA false (pentagonCos^10) (pentagonCosTwo^10) < 0 ∧
    0 ≤ copySlopeB false (pentagonCos^10) (pentagonCosTwo^10) ∧
    (1/4)*copySlopeA false (pentagonCos^10) (pentagonCosTwo^10)+
      copySlopeB false (pentagonCos^10) (pentagonCosTwo^10) < 0 ∧
    FiveClosePairBound 10 (middleCut 10) := by
  obtain ⟨e0,_,e2,_,e4,_⟩ := eig_boxes 10
  have hr0 := sqrt_box (lo := 111364/100000) (hi := 111367/100000) e0.1 e0.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr1 := sqrt_box (lo := 103644/100000) (hi := 103645/100000) e2.1 e2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr2 := sqrt_box (lo := 89758/100000) (hi := 89760/100000) e4.1 e4.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha0 := quotient_box (le_rfl : (1:ℝ) ≤ 1) le_rfl (by norm_num) hr0.1 hr0.2 (by norm_num)
  have ha1 := quotient_box sixCosBounds.2.2.1 sixCosBounds.2.2.2 (by norm_num) hr1.1 hr1.2 (by norm_num)
  have ha2 := quotient_box sixCosBounds.1 sixCosBounds.2.1 (by norm_num) hr2.1 hr2.2 (by norm_num)
  have hb1 := quotient_box sixCosBounds.1 sixCosBounds.2.1 (by norm_num) hr1.1 hr1.2 (by norm_num)
  have hb2 := quotient_box sixCosBounds.2.2.1 sixCosBounds.2.2.2 (by norm_num) hr2.1 hr2.2 (by norm_num)
  have he : ∀ i, 0 < copyEig false (pentagonCos^10) (pentagonCosTwo^10) i := by
    intro i
    fin_cases i
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e0.1]
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e2.1]
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e4.1]
  have hval : (498168:ℝ)/500000 ≤ fiveReferenceTrace 10/5 := by
    unfold fiveReferenceTrace
    rw [show fiveParity 10 = copySign false by norm_num [fiveParity,copySign]]
    change _ ≤ fiveTraceRoot (copySign false) (pentagonCos^10) (pentagonCosTwo^10)/5
    rw [copy_trace false _ _ (fun i => (he i).le)]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg] at hr0 hr1 hr2
    linarith only [hr0.1,hr1.1,hr2.1]
  refine ⟨he,?_,?_,?_,?_⟩
  · simp only [copySlopeA,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.2,ha1.2,ha2.1]
  · simp only [copySlopeB,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.1,hb1.2,hb2.1]
  · simp only [copySlopeA,copySlopeB,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.2,ha1.2,ha2.1,hb1.1,hb2.2]
  · apply close_from_trace_lower 10 (c := 89097/100000) (s := 94902/100000) _ _
      (by norm_num) (by norm_num) (by norm_num) hval (by norm_num) (by norm_num)
    · norm_num [middleCut]
      linarith only [Real.pi_pos]
    · have ht : middleCut 10 ≤ (4713:ℝ)/10000 := by
        norm_num [middleCut]
        linarith only [Real.pi_lt_d20]
      exact (by norm_num : (89097:ℝ)/100000 ≤
        1-(4713/10000)^2/2+(4713/10000)^4/24-(4713/10000)^6/720).trans
        ((cosine_taylor_lower (by norm_num)).trans
          (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num [middleCut]; linarith only [Real.pi_pos])
            (by linarith only [Real.pi_gt_d20]) ht))

private theorem middle_support_11 :
    (∀ i, 0 < copyEig true (pentagonCos^11) (pentagonCosTwo^11) i) ∧
    copySlopeA true (pentagonCos^11) (pentagonCosTwo^11) < 0 ∧
    0 ≤ copySlopeB true (pentagonCos^11) (pentagonCosTwo^11) ∧
    (1/4)*copySlopeA true (pentagonCos^11) (pentagonCosTwo^11)+
      copySlopeB true (pentagonCos^11) (pentagonCosTwo^11) < 0 ∧
    FiveClosePairBound 11 (middleCut 11) := by
  obtain ⟨_,e1,_,e3,_,e5⟩ := eig_boxes 11
  have hr0 := sqrt_box (lo := 89758/100000) (hi := 89760/100000) e1.1 e1.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr1 := sqrt_box (lo := 96950/100000) (hi := 96951/100000) e3.1 e3.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr2 := sqrt_box (lo := 107573/100000) (hi := 107575/100000) e5.1 e5.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha0 := quotient_box (le_rfl : (1:ℝ) ≤ 1) le_rfl (by norm_num) hr0.1 hr0.2 (by norm_num)
  have ha1 := quotient_box sixCosBounds.2.2.1 sixCosBounds.2.2.2 (by norm_num) hr1.1 hr1.2 (by norm_num)
  have ha2 := quotient_box sixCosBounds.1 sixCosBounds.2.1 (by norm_num) hr2.1 hr2.2 (by norm_num)
  have hb1 := quotient_box sixCosBounds.1 sixCosBounds.2.1 (by norm_num) hr1.1 hr1.2 (by norm_num)
  have hb2 := quotient_box sixCosBounds.2.2.1 sixCosBounds.2.2.2 (by norm_num) hr2.1 hr2.2 (by norm_num)
  have he : ∀ i, 0 < copyEig true (pentagonCos^11) (pentagonCosTwo^11) i := by
    intro i
    fin_cases i
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e1.1]
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e3.1]
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e5.1]
  have hval : (498804:ℝ)/500000 ≤ fiveReferenceTrace 11/5 := by
    unfold fiveReferenceTrace
    rw [show fiveParity 11 = copySign true by norm_num [fiveParity,copySign]]
    change _ ≤ fiveTraceRoot (copySign true) (pentagonCos^11) (pentagonCosTwo^11)/5
    rw [copy_trace true _ _ (fun i => (he i).le)]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg] at hr0 hr1 hr2
    linarith only [hr0.1,hr1.1,hr2.1]
  refine ⟨he,?_,?_,?_,?_⟩
  · simp only [copySlopeA,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.1,ha1.1,ha2.2]
  · simp only [copySlopeB,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.1,hb1.2,hb2.1]
  · simp only [copySlopeA,copySlopeB,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.1,ha1.1,ha2.2,ha0.2,hb1.1,hb2.2]
  · apply close_from_trace_lower 11 (c := 87628/100000) (s := 97226/100000) _ _
      (by norm_num) (by norm_num) (by norm_num) hval (by norm_num) (by norm_num)
    · norm_num [middleCut]
      linarith only [Real.pi_pos]
    · have ht : middleCut 11 ≤ (5027:ℝ)/10000 := by
        norm_num [middleCut]
        linarith only [Real.pi_lt_d20]
      exact (by norm_num : (87628:ℝ)/100000 ≤
        1-(5027/10000)^2/2+(5027/10000)^4/24-(5027/10000)^6/720).trans
        ((cosine_taylor_lower (by norm_num)).trans
          (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num [middleCut]; linarith only [Real.pi_pos])
            (by linarith only [Real.pi_gt_d20]) ht))

private theorem middle_support_12 :
    (∀ i, 0 < copyEig false (pentagonCos^12) (pentagonCosTwo^12) i) ∧
    copySlopeA false (pentagonCos^12) (pentagonCosTwo^12) < 0 ∧
    0 ≤ copySlopeB false (pentagonCos^12) (pentagonCosTwo^12) ∧
    (1/4)*copySlopeA false (pentagonCos^12) (pentagonCosTwo^12)+
      copySlopeB false (pentagonCos^12) (pentagonCosTwo^12) < 0 ∧
    FiveClosePairBound 12 (middleCut 12) := by
  obtain ⟨e0,_,e2,_,e4,_⟩ := eig_boxes 12
  have hr0 := sqrt_box (lo := 107573/100000) (hi := 107575/100000) e0.1 e0.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr1 := sqrt_box (lo := 102400/100000) (hi := 102401/100000) e2.1 e2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr2 := sqrt_box (lo := 93423/100000) (hi := 93425/100000) e4.1 e4.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha0 := quotient_box (le_rfl : (1:ℝ) ≤ 1) le_rfl (by norm_num) hr0.1 hr0.2 (by norm_num)
  have ha1 := quotient_box sixCosBounds.2.2.1 sixCosBounds.2.2.2 (by norm_num) hr1.1 hr1.2 (by norm_num)
  have ha2 := quotient_box sixCosBounds.1 sixCosBounds.2.1 (by norm_num) hr2.1 hr2.2 (by norm_num)
  have hb1 := quotient_box sixCosBounds.1 sixCosBounds.2.1 (by norm_num) hr1.1 hr1.2 (by norm_num)
  have hb2 := quotient_box sixCosBounds.2.2.1 sixCosBounds.2.2.2 (by norm_num) hr2.1 hr2.2 (by norm_num)
  have he : ∀ i, 0 < copyEig false (pentagonCos^12) (pentagonCosTwo^12) i := by
    intro i
    fin_cases i
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e0.1]
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e2.1]
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e4.1]
  have hval : (499219:ℝ)/500000 ≤ fiveReferenceTrace 12/5 := by
    unfold fiveReferenceTrace
    rw [show fiveParity 12 = copySign false by norm_num [fiveParity,copySign]]
    change _ ≤ fiveTraceRoot (copySign false) (pentagonCos^12) (pentagonCosTwo^12)/5
    rw [copy_trace false _ _ (fun i => (he i).le)]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg] at hr0 hr1 hr2
    linarith only [hr0.1,hr1.1,hr2.1]
  refine ⟨he,?_,?_,?_,?_⟩
  · simp only [copySlopeA,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.2,ha1.2,ha2.1]
  · simp only [copySlopeB,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.1,hb1.2,hb2.1]
  · simp only [copySlopeA,copySlopeB,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.2,ha1.2,ha2.1,hb1.1,hb2.2]
  · apply close_from_trace_lower 12 (c := 87628/100000) (s := 97877/100000) _ _
      (by norm_num) (by norm_num) (by norm_num) hval (by norm_num) (by norm_num)
    · norm_num [middleCut]
      linarith only [Real.pi_pos]
    · have ht : middleCut 12 ≤ (5027:ℝ)/10000 := by
        norm_num [middleCut]
        linarith only [Real.pi_lt_d20]
      exact (by norm_num : (87628:ℝ)/100000 ≤
        1-(5027/10000)^2/2+(5027/10000)^4/24-(5027/10000)^6/720).trans
        ((cosine_taylor_lower (by norm_num)).trans
          (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num [middleCut]; linarith only [Real.pi_pos])
            (by linarith only [Real.pi_gt_d20]) ht))

private theorem middle_support_13 :
    (∀ i, 0 < copyEig true (pentagonCos^13) (pentagonCosTwo^13) i) ∧
    copySlopeA true (pentagonCos^13) (pentagonCosTwo^13) < 0 ∧
    0 ≤ copySlopeB true (pentagonCos^13) (pentagonCosTwo^13) ∧
    (1/4)*copySlopeA true (pentagonCos^13) (pentagonCosTwo^13)+
      copySlopeB true (pentagonCos^13) (pentagonCosTwo^13) < 0 ∧
    FiveClosePairBound 13 (middleCut 13) := by
  obtain ⟨_,e1,_,e3,_,e5⟩ := eig_boxes 13
  have hr0 := sqrt_box (lo := 93423/100000) (hi := 93425/100000) e1.1 e1.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr1 := sqrt_box (lo := 98014/100000) (hi := 98016/100000) e3.1 e3.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hr2 := sqrt_box (lo := 105018/100000) (hi := 105020/100000) e5.1 e5.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha0 := quotient_box (le_rfl : (1:ℝ) ≤ 1) le_rfl (by norm_num) hr0.1 hr0.2 (by norm_num)
  have ha1 := quotient_box sixCosBounds.2.2.1 sixCosBounds.2.2.2 (by norm_num) hr1.1 hr1.2 (by norm_num)
  have ha2 := quotient_box sixCosBounds.1 sixCosBounds.2.1 (by norm_num) hr2.1 hr2.2 (by norm_num)
  have hb1 := quotient_box sixCosBounds.1 sixCosBounds.2.1 (by norm_num) hr1.1 hr1.2 (by norm_num)
  have hb2 := quotient_box sixCosBounds.2.2.1 sixCosBounds.2.2.2 (by norm_num) hr2.1 hr2.2 (by norm_num)
  have he : ∀ i, 0 < copyEig true (pentagonCos^13) (pentagonCosTwo^13) i := by
    intro i
    fin_cases i
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e1.1]
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e3.1]
    · norm_num [copyEig,copyD,copyC]
      nlinarith only [e5.1]
  have hval : (499487:ℝ)/500000 ≤ fiveReferenceTrace 13/5 := by
    unfold fiveReferenceTrace
    rw [show fiveParity 13 = copySign true by norm_num [fiveParity,copySign]]
    change _ ≤ fiveTraceRoot (copySign true) (pentagonCos^13) (pentagonCosTwo^13)/5
    rw [copy_trace true _ _ (fun i => (he i).le)]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg] at hr0 hr1 hr2
    linarith only [hr0.1,hr1.1,hr2.1]
  refine ⟨he,?_,?_,?_,?_⟩
  · simp only [copySlopeA,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.1,ha1.1,ha2.2]
  · simp only [copySlopeB,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.1,hb1.2,hb2.1]
  · simp only [copySlopeA,copySlopeB,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    norm_num [copyEig,copyD,copyC,copyW]
    simp only [sub_eq_add_neg,neg_div,one_div] at ha0 ha1 ha2 hb1 hb2 ⊢
    linarith only [ha0.1,ha1.1,ha2.2,ha0.2,hb1.1,hb2.2]
  · apply close_from_trace_lower 13 (c := 87628/100000) (s := 98374/100000) _ _
      (by norm_num) (by norm_num) (by norm_num) hval (by norm_num) (by norm_num)
    · norm_num [middleCut]
      linarith only [Real.pi_pos]
    · have ht : middleCut 13 ≤ (5027:ℝ)/10000 := by
        norm_num [middleCut]
        linarith only [Real.pi_lt_d20]
      exact (by norm_num : (87628:ℝ)/100000 ≤
        1-(5027/10000)^2/2+(5027/10000)^4/24-(5027/10000)^6/720).trans
        ((cosine_taylor_lower (by norm_num)).trans
          (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num [middleCut]; linarith only [Real.pi_pos])
            (by linarith only [Real.pi_gt_d20]) ht))

theorem middle_support (k : ℕ) (hk : 8 ≤ k) (hK : k ≤ 13) :
    let odd : Bool := k % 2 = 1
    let a := pentagonCos^k
    let b := pentagonCosTwo^k
    (∀ i, 0 < copyEig odd a b i) ∧
    copySlopeA odd a b < 0 ∧ 0 ≤ copySlopeB odd a b ∧
    (1/4)*copySlopeA odd a b+copySlopeB odd a b < 0 ∧
    FiveClosePairBound k (middleCut k) := by
  interval_cases k
  · exact middle_support_8
  · exact middle_support_9
  · exact middle_support_10
  · exact middle_support_11
  · exact middle_support_12
  · exact middle_support_13

end EB93
