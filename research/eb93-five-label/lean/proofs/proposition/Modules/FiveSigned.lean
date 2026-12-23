import GapQuadratic

open Matrix BigOperators

namespace EB93

noncomputable def signedSquare (a b x : ℝ) : ℝ :=
  if x ≤ 0 then a*x^2 else b*x^2

noncomputable def fiveSignedQ (u : Fin 5 → ℝ) : ℝ :=
  (∑ i, signedSquare 50 100 (u i)) -
    ∑ i, signedSquare 39 13 (u i+u (i+1))

private theorem signed_expansion (a b x y : ℝ) (h : x ≤ y) :
    signedSquare a b (y-x) = b*(y-x)^2 ∧ signedSquare a b (x-y) = a*(x-y)^2 := by
  constructor
  · by_cases hn : y-x ≤ 0
    · have he : y-x = 0 := le_antisymm hn (sub_nonneg.mpr h)
      simp [signedSquare,he]
    · simp [signedSquare,hn]
  · simp [signedSquare,sub_nonpos.mpr h]

private theorem chamber_01234 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 (p-(0:ℝ)) + signedSquare 50 100 ((p+q)-p) + signedSquare 50 100 ((p+q+r)-(p+q)) + signedSquare 50 100 ((p+q+r+s)-(p+q+r)) + signedSquare 50 100 ((0:ℝ)-(p+q+r+s))) -
      (signedSquare 39 13 ((p+q)-(0:ℝ)) + signedSquare 39 13 ((p+q+r)-p) + signedSquare 39 13 ((p+q+r+s)-(p+q)) + signedSquare 39 13 ((0:ℝ)-(p+q+r)) + signedSquare 39 13 (p-(p+q+r+s))) := by
  rw [((signed_expansion 50 100 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2)]
  have h : 0 ≤ (98)*(p+((-1:ℝ)/49)*q+((11:ℝ)/98)*r+((25:ℝ)/49)*s)^2 +
      ((2252:ℝ)/49)*(q+((-999:ℝ)/1126)*r+((589:ℝ)/2252)*s)^2 +
      ((9671:ℝ)/1126)*(r+((3437:ℝ)/9671)*s)^2 +
      ((2640613:ℝ)/38684)*(s)^2 := by positivity
  convert h using 1
  ring

private theorem chamber_01243 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 (p-(0:ℝ)) + signedSquare 50 100 ((p+q)-p) + signedSquare 50 100 ((p+q+r+s)-(p+q)) + signedSquare 50 100 ((p+q+r)-(p+q+r+s)) + signedSquare 50 100 ((0:ℝ)-(p+q+r))) -
      (signedSquare 39 13 ((p+q)-(0:ℝ)) + signedSquare 39 13 ((p+q+r+s)-p) + signedSquare 39 13 ((p+q+r)-(p+q)) + signedSquare 39 13 ((0:ℝ)-(p+q+r+s)) + signedSquare 39 13 (p-(p+q+r))) := by
  rw [((signed_expansion 50 100 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q+r) (by linarith only [hp,hq,hr,hs])).2)]
  have h : 0 ≤ (98)*(p+((-1:ℝ)/49)*q+((11:ℝ)/98)*r+((-39:ℝ)/98)*s)^2 +
      ((2252:ℝ)/49)*(q+((-999:ℝ)/1126)*r+((-2587:ℝ)/2252)*s)^2 +
      ((9671:ℝ)/1126)*(r+((6234:ℝ)/9671)*s)^2 +
      ((706413:ℝ)/38684)*(s)^2 := by positivity
  convert h using 1
  ring

private theorem chamber_01324 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 (p-(0:ℝ)) + signedSquare 50 100 ((p+q+r)-p) + signedSquare 50 100 ((p+q)-(p+q+r)) + signedSquare 50 100 ((p+q+r+s)-(p+q)) + signedSquare 50 100 ((0:ℝ)-(p+q+r+s))) -
      (signedSquare 39 13 ((p+q+r)-(0:ℝ)) + signedSquare 39 13 ((p+q)-p) + signedSquare 39 13 ((p+q+r+s)-(p+q+r)) + signedSquare 39 13 ((0:ℝ)-(p+q)) + signedSquare 39 13 (p-(p+q+r+s))) := by
  rw [((signed_expansion 50 100 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2)]
  have h : 0 ≤ (98)*(p+((-1:ℝ)/49)*q+((37:ℝ)/98)*r+((25:ℝ)/49)*s)^2 +
      ((2252:ℝ)/49)*(q+((37:ℝ)/2252)*r+((589:ℝ)/2252)*s)^2 +
      ((527009:ℝ)/2252)*(r+((207015:ℝ)/527009)*s)^2 +
      ((35032153:ℝ)/1054018)*(s)^2 +
      (196:ℝ)*q*r := by positivity
  convert h using 1
  ring

private theorem chamber_01342 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 (p-(0:ℝ)) + signedSquare 50 100 ((p+q+r+s)-p) + signedSquare 50 100 ((p+q)-(p+q+r+s)) + signedSquare 50 100 ((p+q+r)-(p+q)) + signedSquare 50 100 ((0:ℝ)-(p+q+r))) -
      (signedSquare 39 13 ((p+q+r+s)-(0:ℝ)) + signedSquare 39 13 ((p+q)-p) + signedSquare 39 13 ((p+q+r)-(p+q+r+s)) + signedSquare 39 13 ((0:ℝ)-(p+q)) + signedSquare 39 13 (p-(p+q+r))) := by
  rw [((signed_expansion 50 100 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q+r) (by linarith only [hp,hq,hr,hs])).2)]
  have h : 0 ≤ (98)*(p+((-1:ℝ)/49)*q+((37:ℝ)/98)*r+((-13:ℝ)/98)*s)^2 +
      ((2252:ℝ)/49)*(q+((37:ℝ)/2252)*r+((-13:ℝ)/2252)*s)^2 +
      ((527009:ℝ)/2252)*(r+((319587:ℝ)/527009)*s)^2 +
      ((5383856:ℝ)/527009)*(s)^2 +
      (196:ℝ)*q*r +
      (174:ℝ)*q*s := by positivity
  convert h using 1
  ring

private theorem chamber_01423 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 (p-(0:ℝ)) + signedSquare 50 100 ((p+q+r)-p) + signedSquare 50 100 ((p+q+r+s)-(p+q+r)) + signedSquare 50 100 ((p+q)-(p+q+r+s)) + signedSquare 50 100 ((0:ℝ)-(p+q))) -
      (signedSquare 39 13 ((p+q+r)-(0:ℝ)) + signedSquare 39 13 ((p+q+r+s)-p) + signedSquare 39 13 ((p+q)-(p+q+r)) + signedSquare 39 13 ((0:ℝ)-(p+q+r+s)) + signedSquare 39 13 (p-(p+q))) := by
  rw [((signed_expansion 50 100 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q) (by linarith only [hp,hq,hr,hs])).2)]
  have h : 0 ≤ (98)*(p+((-1:ℝ)/49)*q+((-26:ℝ)/49)*r+((-39:ℝ)/98)*s)^2 +
      ((2252:ℝ)/49)*(q+((183:ℝ)/563)*r+((-2587:ℝ)/2252)*s)^2 +
      ((7630:ℝ)/563)*(r+((-89:ℝ)/218)*s)^2 +
      ((8533:ℝ)/436)*(s)^2 +
      (38:ℝ)*q*r := by positivity
  convert h using 1
  ring

private theorem chamber_01432 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 (p-(0:ℝ)) + signedSquare 50 100 ((p+q+r+s)-p) + signedSquare 50 100 ((p+q+r)-(p+q+r+s)) + signedSquare 50 100 ((p+q)-(p+q+r)) + signedSquare 50 100 ((0:ℝ)-(p+q))) -
      (signedSquare 39 13 ((p+q+r+s)-(0:ℝ)) + signedSquare 39 13 ((p+q+r)-p) + signedSquare 39 13 ((p+q)-(p+q+r+s)) + signedSquare 39 13 ((0:ℝ)-(p+q+r)) + signedSquare 39 13 (p-(p+q))) := by
  rw [((signed_expansion 50 100 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q) (by linarith only [hp,hq,hr,hs])).2)]
  have h : 0 ≤ (98)*(p+((-1:ℝ)/49)*q+((-26:ℝ)/49)*r+((-13:ℝ)/98)*s)^2 +
      ((2252:ℝ)/49)*(q+((-13:ℝ)/563)*r+((-13:ℝ)/2252)*s)^2 +
      ((10350:ℝ)/563)*(r+((23137:ℝ)/10350)*s)^2 +
      ((91199:ℝ)/20700)*(s)^2 +
      (70:ℝ)*q*r +
      (174:ℝ)*q*s := by positivity
  convert h using 1
  ring

private theorem chamber_02134 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q)-(0:ℝ)) + signedSquare 50 100 (p-(p+q)) + signedSquare 50 100 ((p+q+r)-p) + signedSquare 50 100 ((p+q+r+s)-(p+q+r)) + signedSquare 50 100 ((0:ℝ)-(p+q+r+s))) -
      (signedSquare 39 13 (p-(0:ℝ)) + signedSquare 39 13 ((p+q+r)-(p+q)) + signedSquare 39 13 ((p+q+r+s)-p) + signedSquare 39 13 ((0:ℝ)-(p+q+r)) + signedSquare 39 13 ((p+q)-(p+q+r+s))) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2)]
  have h : 0 ≤ (98)*(p+(0)*q+(0)*r+((25:ℝ)/49)*s)^2 +
      (248)*(q+((49:ℝ)/124)*r+((37:ℝ)/248)*s)^2 +
      ((451:ℝ)/62)*(r+((-2061:ℝ)/902)*s)^2 +
      ((1281389:ℝ)/44198)*(s)^2 +
      (222:ℝ)*p*q +
      (22:ℝ)*p*r := by positivity
  convert h using 1
  ring

private theorem chamber_02143 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q)-(0:ℝ)) + signedSquare 50 100 (p-(p+q)) + signedSquare 50 100 ((p+q+r+s)-p) + signedSquare 50 100 ((p+q+r)-(p+q+r+s)) + signedSquare 50 100 ((0:ℝ)-(p+q+r))) -
      (signedSquare 39 13 (p-(0:ℝ)) + signedSquare 39 13 ((p+q+r+s)-(p+q)) + signedSquare 39 13 ((p+q+r)-p) + signedSquare 39 13 ((0:ℝ)-(p+q+r+s)) + signedSquare 39 13 ((p+q)-(p+q+r))) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).2)]
  have h : 0 ≤ (98)*(p+(0)*q+((11:ℝ)/98)*r+((-39:ℝ)/98)*s)^2 +
      (248)*(q+(0)*r+((61:ℝ)/248)*s)^2 +
      ((4387:ℝ)/98)*(r+((5133:ℝ)/4387)*s)^2 +
      ((6736005:ℝ)/1087976)*(s)^2 +
      (222:ℝ)*p*q +
      (196:ℝ)*q*r := by positivity
  convert h using 1
  ring

private theorem chamber_02314 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q+r)-(0:ℝ)) + signedSquare 50 100 (p-(p+q+r)) + signedSquare 50 100 ((p+q)-p) + signedSquare 50 100 ((p+q+r+s)-(p+q)) + signedSquare 50 100 ((0:ℝ)-(p+q+r+s))) -
      (signedSquare 39 13 (p-(0:ℝ)) + signedSquare 39 13 ((p+q)-(p+q+r)) + signedSquare 39 13 ((p+q+r+s)-p) + signedSquare 39 13 ((0:ℝ)-(p+q)) + signedSquare 39 13 ((p+q+r)-(p+q+r+s))) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2)]
  have h : 0 ≤ (98)*(p+((111:ℝ)/98)*q+(0)*r+(0)*s)^2 +
      ((11983:ℝ)/98)*(q+(0)*r+((3626:ℝ)/11983)*s)^2 +
      (248)*(r+((137:ℝ)/248)*s)^2 +
      ((33053729:ℝ)/2971784)*(s)^2 +
      (300:ℝ)*p*r +
      (100:ℝ)*p*s +
      (374:ℝ)*q*r := by positivity
  convert h using 1
  ring

private theorem chamber_02341 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q+r+s)-(0:ℝ)) + signedSquare 50 100 (p-(p+q+r+s)) + signedSquare 50 100 ((p+q)-p) + signedSquare 50 100 ((p+q+r)-(p+q)) + signedSquare 50 100 ((0:ℝ)-(p+q+r))) -
      (signedSquare 39 13 (p-(0:ℝ)) + signedSquare 39 13 ((p+q)-(p+q+r+s)) + signedSquare 39 13 ((p+q+r)-p) + signedSquare 39 13 ((0:ℝ)-(p+q)) + signedSquare 39 13 ((p+q+r+s)-(p+q+r))) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1)]
  have h : 0 ≤ (98)*(p+(0)*q+(0)*r+(0)*s)^2 +
      (248)*(q+((187:ℝ)/248)*r+((75:ℝ)/124)*s)^2 +
      ((26535:ℝ)/248)*(r+((-6:ℝ)/305)*s)^2 +
      ((2206:ℝ)/305)*(s)^2 +
      (222:ℝ)*p*q +
      (300:ℝ)*p*r +
      (200:ℝ)*p*s := by positivity
  convert h using 1
  ring

private theorem chamber_02413 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q+r)-(0:ℝ)) + signedSquare 50 100 (p-(p+q+r)) + signedSquare 50 100 ((p+q+r+s)-p) + signedSquare 50 100 ((p+q)-(p+q+r+s)) + signedSquare 50 100 ((0:ℝ)-(p+q))) -
      (signedSquare 39 13 (p-(0:ℝ)) + signedSquare 39 13 ((p+q+r+s)-(p+q+r)) + signedSquare 39 13 ((p+q)-p) + signedSquare 39 13 ((0:ℝ)-(p+q+r+s)) + signedSquare 39 13 ((p+q+r)-(p+q))) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).1)]
  have h : 0 ≤ (98)*(p+(0)*q+(0)*r+((-39:ℝ)/98)*s)^2 +
      (248)*(q+((211:ℝ)/248)*r+((61:ℝ)/248)*s)^2 +
      ((16983:ℝ)/248)*(r+((14657:ℝ)/16983)*s)^2 +
      ((27410297:ℝ)/1664334)*(s)^2 +
      (222:ℝ)*p*q +
      (122:ℝ)*p*r := by positivity
  convert h using 1
  ring

private theorem chamber_02431 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q+r+s)-(0:ℝ)) + signedSquare 50 100 (p-(p+q+r+s)) + signedSquare 50 100 ((p+q+r)-p) + signedSquare 50 100 ((p+q)-(p+q+r)) + signedSquare 50 100 ((0:ℝ)-(p+q))) -
      (signedSquare 39 13 (p-(0:ℝ)) + signedSquare 39 13 ((p+q+r)-(p+q+r+s)) + signedSquare 39 13 ((p+q)-p) + signedSquare 39 13 ((0:ℝ)-(p+q+r)) + signedSquare 39 13 ((p+q+r+s)-(p+q))) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1)]
  have h : 0 ≤ (98)*(p+(0)*q+((61:ℝ)/98)*r+(0)*s)^2 +
      (248)*(q+((211:ℝ)/248)*r+((75:ℝ)/124)*s)^2 +
      ((370763:ℝ)/12152)*(r+((113974:ℝ)/370763)*s)^2 +
      ((1628036:ℝ)/370763)*(s)^2 +
      (222:ℝ)*p*q +
      (200:ℝ)*p*s := by positivity
  convert h using 1
  ring

private theorem chamber_03124 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q)-(0:ℝ)) + signedSquare 50 100 ((p+q+r)-(p+q)) + signedSquare 50 100 (p-(p+q+r)) + signedSquare 50 100 ((p+q+r+s)-p) + signedSquare 50 100 ((0:ℝ)-(p+q+r+s))) -
      (signedSquare 39 13 ((p+q+r)-(0:ℝ)) + signedSquare 39 13 (p-(p+q)) + signedSquare 39 13 ((p+q+r+s)-(p+q+r)) + signedSquare 39 13 ((0:ℝ)-p) + signedSquare 39 13 ((p+q)-(p+q+r+s))) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2)]
  have h : 0 ≤ (98)*(p+(0)*q+((37:ℝ)/98)*r+(0)*s)^2 +
      (248)*(q+((187:ℝ)/248)*r+((75:ℝ)/124)*s)^2 +
      ((1130459:ℝ)/12152)*(r+((-25578:ℝ)/1130459)*s)^2 +
      ((8169340:ℝ)/1130459)*(s)^2 +
      (274:ℝ)*p*q +
      (100:ℝ)*p*s := by positivity
  convert h using 1
  ring

private theorem chamber_03142 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q)-(0:ℝ)) + signedSquare 50 100 ((p+q+r+s)-(p+q)) + signedSquare 50 100 (p-(p+q+r+s)) + signedSquare 50 100 ((p+q+r)-p) + signedSquare 50 100 ((0:ℝ)-(p+q+r))) -
      (signedSquare 39 13 ((p+q+r+s)-(0:ℝ)) + signedSquare 39 13 (p-(p+q)) + signedSquare 39 13 ((p+q+r)-(p+q+r+s)) + signedSquare 39 13 ((0:ℝ)-p) + signedSquare 39 13 ((p+q)-(p+q+r))) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).2)]
  have h : 0 ≤ (98)*(p+(0)*q+((37:ℝ)/98)*r+((-13:ℝ)/98)*s)^2 +
      (248)*(q+(0)*r+((37:ℝ)/248)*s)^2 +
      ((22935:ℝ)/98)*(r+((13907:ℝ)/22935)*s)^2 +
      ((26773361:ℝ)/5687880)*(s)^2 +
      (274:ℝ)*p*q +
      (374:ℝ)*q*r := by positivity
  convert h using 1
  ring

private theorem chamber_03214 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q+r)-(0:ℝ)) + signedSquare 50 100 ((p+q)-(p+q+r)) + signedSquare 50 100 (p-(p+q)) + signedSquare 50 100 ((p+q+r+s)-p) + signedSquare 50 100 ((0:ℝ)-(p+q+r+s))) -
      (signedSquare 39 13 ((p+q)-(0:ℝ)) + signedSquare 39 13 (p-(p+q+r)) + signedSquare 39 13 ((p+q+r+s)-(p+q)) + signedSquare 39 13 ((0:ℝ)-p) + signedSquare 39 13 ((p+q+r)-(p+q+r+s))) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2)]
  have h : 0 ≤ (98)*(p+(0)*q+(0)*r+(0)*s)^2 +
      (248)*(q+((211:ℝ)/248)*r+((75:ℝ)/124)*s)^2 +
      ((16983:ℝ)/248)*(r+((2326:ℝ)/16983)*s)^2 +
      ((101722:ℝ)/16983)*(s)^2 +
      (274:ℝ)*p*q +
      (300:ℝ)*p*r +
      (100:ℝ)*p*s := by positivity
  convert h using 1
  ring

private theorem chamber_03241 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q+r+s)-(0:ℝ)) + signedSquare 50 100 ((p+q)-(p+q+r+s)) + signedSquare 50 100 (p-(p+q)) + signedSquare 50 100 ((p+q+r)-p) + signedSquare 50 100 ((0:ℝ)-(p+q+r))) -
      (signedSquare 39 13 ((p+q)-(0:ℝ)) + signedSquare 39 13 (p-(p+q+r+s)) + signedSquare 39 13 ((p+q+r)-(p+q)) + signedSquare 39 13 ((0:ℝ)-p) + signedSquare 39 13 ((p+q+r+s)-(p+q+r))) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1)]
  have h : 0 ≤ (98)*(p+(0)*q+(0)*r+(0)*s)^2 +
      (248)*(q+((211:ℝ)/248)*r+((61:ℝ)/248)*s)^2 +
      ((16983:ℝ)/248)*(r+((14657:ℝ)/16983)*s)^2 +
      ((543280:ℝ)/16983)*(s)^2 +
      (274:ℝ)*p*q +
      (300:ℝ)*p*r +
      (200:ℝ)*p*s := by positivity
  convert h using 1
  ring

private theorem chamber_03412 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q+r)-(0:ℝ)) + signedSquare 50 100 ((p+q+r+s)-(p+q+r)) + signedSquare 50 100 (p-(p+q+r+s)) + signedSquare 50 100 ((p+q)-p) + signedSquare 50 100 ((0:ℝ)-(p+q))) -
      (signedSquare 39 13 ((p+q+r+s)-(0:ℝ)) + signedSquare 39 13 (p-(p+q+r)) + signedSquare 39 13 ((p+q)-(p+q+r+s)) + signedSquare 39 13 ((0:ℝ)-p) + signedSquare 39 13 ((p+q+r)-(p+q))) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).1)]
  have h : 0 ≤ (98)*(p+(0)*q+(0)*r+((-13:ℝ)/98)*s)^2 +
      (248)*(q+((49:ℝ)/124)*r+((37:ℝ)/248)*s)^2 +
      ((451:ℝ)/62)*(r+((-2061:ℝ)/902)*s)^2 +
      ((1166335:ℝ)/22099)*(s)^2 +
      (274:ℝ)*p*q +
      (174:ℝ)*p*r := by positivity
  convert h using 1
  ring

private theorem chamber_03421 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q+r+s)-(0:ℝ)) + signedSquare 50 100 ((p+q+r)-(p+q+r+s)) + signedSquare 50 100 (p-(p+q+r)) + signedSquare 50 100 ((p+q)-p) + signedSquare 50 100 ((0:ℝ)-(p+q))) -
      (signedSquare 39 13 ((p+q+r)-(0:ℝ)) + signedSquare 39 13 (p-(p+q+r+s)) + signedSquare 39 13 ((p+q)-(p+q+r)) + signedSquare 39 13 ((0:ℝ)-p) + signedSquare 39 13 ((p+q+r+s)-(p+q))) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1)]
  have h : 0 ≤ (98)*(p+(0)*q+(0)*r+(0)*s)^2 +
      (248)*(q+((49:ℝ)/124)*r+((61:ℝ)/248)*s)^2 +
      ((451:ℝ)/62)*(r+((2963:ℝ)/902)*s)^2 +
      ((4061:ℝ)/902)*(s)^2 +
      (274:ℝ)*p*q +
      (174:ℝ)*p*r +
      (200:ℝ)*p*s := by positivity
  convert h using 1
  ring

private theorem chamber_04123 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q)-(0:ℝ)) + signedSquare 50 100 ((p+q+r)-(p+q)) + signedSquare 50 100 ((p+q+r+s)-(p+q+r)) + signedSquare 50 100 (p-(p+q+r+s)) + signedSquare 50 100 ((0:ℝ)-p)) -
      (signedSquare 39 13 ((p+q+r)-(0:ℝ)) + signedSquare 39 13 ((p+q+r+s)-(p+q)) + signedSquare 39 13 (p-(p+q+r)) + signedSquare 39 13 ((0:ℝ)-(p+q+r+s)) + signedSquare 39 13 ((p+q)-p)) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q) (by linarith only [hp,hq,hr,hs])).1)]
  have h : 0 ≤ (98)*(p+((24:ℝ)/49)*q+((-26:ℝ)/49)*r+((-39:ℝ)/98)*s)^2 +
      ((1102:ℝ)/49)*(q+((-761:ℝ)/1102)*r+((1475:ℝ)/1102)*s)^2 +
      ((8467:ℝ)/1102)*(r+((-2101:ℝ)/8467)*s)^2 +
      ((706413:ℝ)/16934)*(s)^2 := by positivity
  convert h using 1
  ring

private theorem chamber_04132 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q)-(0:ℝ)) + signedSquare 50 100 ((p+q+r+s)-(p+q)) + signedSquare 50 100 ((p+q+r)-(p+q+r+s)) + signedSquare 50 100 (p-(p+q+r)) + signedSquare 50 100 ((0:ℝ)-p)) -
      (signedSquare 39 13 ((p+q+r+s)-(0:ℝ)) + signedSquare 39 13 ((p+q+r)-(p+q)) + signedSquare 39 13 (p-(p+q+r+s)) + signedSquare 39 13 ((0:ℝ)-(p+q+r)) + signedSquare 39 13 ((p+q)-p)) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q) (by linarith only [hp,hq,hr,hs])).1)]
  have h : 0 ≤ (98)*(p+((19:ℝ)/49)*q+((-26:ℝ)/49)*r+((-13:ℝ)/98)*s)^2 +
      ((1532:ℝ)/49)*(q+((-1021:ℝ)/1532)*r+((-2301:ℝ)/1532)*s)^2 +
      ((6927:ℝ)/1532)*(r+((-99:ℝ)/2309)*s)^2 +
      ((118851:ℝ)/4618)*(s)^2 +
      (20:ℝ)*p*q +
      (20:ℝ)*r*s := by positivity
  convert h using 1
  ring

private theorem chamber_04213 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q+r)-(0:ℝ)) + signedSquare 50 100 ((p+q)-(p+q+r)) + signedSquare 50 100 ((p+q+r+s)-(p+q)) + signedSquare 50 100 (p-(p+q+r+s)) + signedSquare 50 100 ((0:ℝ)-p)) -
      (signedSquare 39 13 ((p+q)-(0:ℝ)) + signedSquare 39 13 ((p+q+r+s)-(p+q+r)) + signedSquare 39 13 (p-(p+q)) + signedSquare 39 13 ((0:ℝ)-(p+q+r+s)) + signedSquare 39 13 ((p+q+r)-p)) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 p (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q+r) (by linarith only [hp,hq,hr,hs])).1)]
  have h : 0 ≤ (98)*(p+(0)*q+(0)*r+((-39:ℝ)/98)*s)^2 +
      (46)*(q+(0)*r+((11:ℝ)/46)*s)^2 +
      (248)*(r+((111:ℝ)/248)*s)^2 +
      ((8431753:ℝ)/279496)*(s)^2 +
      (96:ℝ)*p*q +
      (122:ℝ)*p*r +
      (196:ℝ)*q*r := by positivity
  convert h using 1
  ring

private theorem chamber_04231 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q+r+s)-(0:ℝ)) + signedSquare 50 100 ((p+q)-(p+q+r+s)) + signedSquare 50 100 ((p+q+r)-(p+q)) + signedSquare 50 100 (p-(p+q+r)) + signedSquare 50 100 ((0:ℝ)-p)) -
      (signedSquare 39 13 ((p+q)-(0:ℝ)) + signedSquare 39 13 ((p+q+r)-(p+q+r+s)) + signedSquare 39 13 (p-(p+q)) + signedSquare 39 13 ((0:ℝ)-(p+q+r)) + signedSquare 39 13 ((p+q+r+s)-p)) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 p (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1)]
  have h : 0 ≤ (98)*(p+(0)*q+((61:ℝ)/98)*r+(0)*s)^2 +
      (46)*(q+(0)*r+(0)*s)^2 +
      ((20583:ℝ)/98)*(r+((13426:ℝ)/20583)*s)^2 +
      ((177772:ℝ)/20583)*(s)^2 +
      (96:ℝ)*p*q +
      (200:ℝ)*p*s +
      (196:ℝ)*q*r +
      (174:ℝ)*q*s := by positivity
  convert h using 1
  ring

private theorem chamber_04312 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q+r)-(0:ℝ)) + signedSquare 50 100 ((p+q+r+s)-(p+q+r)) + signedSquare 50 100 ((p+q)-(p+q+r+s)) + signedSquare 50 100 (p-(p+q)) + signedSquare 50 100 ((0:ℝ)-p)) -
      (signedSquare 39 13 ((p+q+r+s)-(0:ℝ)) + signedSquare 39 13 ((p+q)-(p+q+r)) + signedSquare 39 13 (p-(p+q+r+s)) + signedSquare 39 13 ((0:ℝ)-(p+q)) + signedSquare 39 13 ((p+q+r)-p)) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q+r) (by linarith only [hp,hq,hr,hs])).1)]
  have h : 0 ≤ (98)*(p+((24:ℝ)/49)*q+(0)*r+((-13:ℝ)/98)*s)^2 +
      ((1102:ℝ)/49)*(q+(0)*r+((-1118:ℝ)/551)*s)^2 +
      (46)*(r+((-1:ℝ)/23)*s)^2 +
      ((91199:ℝ)/25346)*(s)^2 +
      (174:ℝ)*p*r +
      (70:ℝ)*q*r := by positivity
  convert h using 1
  ring

private theorem chamber_04321 (p q r s : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (signedSquare 50 100 ((p+q+r+s)-(0:ℝ)) + signedSquare 50 100 ((p+q+r)-(p+q+r+s)) + signedSquare 50 100 ((p+q)-(p+q+r)) + signedSquare 50 100 (p-(p+q)) + signedSquare 50 100 ((0:ℝ)-p)) -
      (signedSquare 39 13 ((p+q+r)-(0:ℝ)) + signedSquare 39 13 ((p+q)-(p+q+r+s)) + signedSquare 39 13 (p-(p+q+r)) + signedSquare 39 13 ((0:ℝ)-(p+q)) + signedSquare 39 13 ((p+q+r+s)-p)) := by
  rw [((signed_expansion 50 100 (0:ℝ) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 50 100 (p+q+r) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (p+q) (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 p (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 50 100 (0:ℝ) p (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q+r) (by linarith only [hp,hq,hr,hs])).1),
    ((signed_expansion 39 13 (p+q) (p+q+r+s) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q+r) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 (0:ℝ) (p+q) (by linarith only [hp,hq,hr,hs])).2),
    ((signed_expansion 39 13 p (p+q+r+s) (by linarith only [hp,hq,hr,hs])).1)]
  have h : 0 ≤ (98)*(p+((24:ℝ)/49)*q+(0)*r+(0)*s)^2 +
      ((1102:ℝ)/49)*(q+(0)*r+(0)*s)^2 +
      (46)*(r+((24:ℝ)/23)*s)^2 +
      ((1102:ℝ)/23)*(s)^2 +
      (174:ℝ)*p*r +
      (200:ℝ)*p*s +
      (70:ℝ)*q*r +
      (174:ℝ)*q*s := by positivity
  convert h using 1
  ring


private noncomputable def signedPotential (y : Fin 5 → ℝ) : ℝ :=
  (∑ i, signedSquare 50 100 (y (i+1)-y i)) -
     ∑ i, signedSquare 39 13 (y (i+2)-y i)

private theorem signedPotential_translate (t : ℝ) (y : Fin 5 → ℝ) :
    signedPotential (fun i => t+y i) = signedPotential y := by
  simp [signedPotential,add_sub_add_left_eq_sub]

private theorem signedPotential_rotate (y : Fin 5 → ℝ) (k : Fin 5) :
    signedPotential (fun i => y (i+k)) = signedPotential y := by
  unfold signedPotential
  have h (a b : ℝ) (j : Fin 5) :
      (∑ i, signedSquare a b (y (i+j+k)-y (i+k))) =
      ∑ i, signedSquare a b (y (i+j)-y i) := by
    rw [show (∑ i : Fin 5, signedSquare a b (y (i+j+k)-y (i+k))) =
      ∑ i : Fin 5, signedSquare a b (y (i+k+j)-y (i+k)) by simp only [add_right_comm]]
    exact Equiv.sum_comp (Equiv.addRight k) (fun i => signedSquare a b (y (i+j)-y i))
  rw [h, h]


private theorem vecDiffSum (f : ℝ → ℝ) (a b c d e : ℝ) :
    ((∑ i : Fin 5, f ((![a,b,c,d,e] : Fin 5 → ℝ) (i+1)-(![a,b,c,d,e] : Fin 5 → ℝ) i)) =
      f (b-a) + f (c-b) + f (d-c) + f (e-d) + f (a-e)) ∧
    ((∑ i : Fin 5, f ((![a,b,c,d,e] : Fin 5 → ℝ) (i+2)-(![a,b,c,d,e] : Fin 5 → ℝ) i)) =
      f (c-a) + f (d-b) + f (e-c) + f (a-d) + f (b-e)) := by
  constructor <;> simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    add_zero, show (Fin.succ (0 : Fin 4)) = (1:Fin 5) by decide,
    show (Fin.succ (Fin.succ (0 : Fin 3))) = (2:Fin 5) by decide,
    show (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))) = (3:Fin 5) by decide,
    show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))))) = (4:Fin 5) by decide,
    show (0:Fin 5)+1=1 by decide,
    show (1:Fin 5)+1=2 by decide,
    show (2:Fin 5)+1=3 by decide,
    show (3:Fin 5)+1=4 by decide,
    show (4:Fin 5)+1=0 by decide,
    show (0:Fin 5)+2=2 by decide,
    show (1:Fin 5)+2=3 by decide,
    show (2:Fin 5)+2=4 by decide,
    show (3:Fin 5)+2=0 by decide,
    show (4:Fin 5)+2=1 by decide]
  all_goals simp only [
    ← show (Fin.succ (0 : Fin 4)) = (1:Fin 5) by decide,
    ← show (Fin.succ (Fin.succ (0 : Fin 3))) = (2:Fin 5) by decide,
    ← show (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))) = (3:Fin 5) by decide,
    ← show (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))))) = (4:Fin 5) by decide,Matrix.cons_val_zero,Matrix.cons_val_succ,add_assoc]
private theorem ordered_01234 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 1) (h2 : y 1 ≤ y 2)
    (h3 : y 2 ≤ y 3) (h4 : y 3 ≤ y 4) :
    0 ≤ signedPotential y := by
  let p := y 1 - y 0
  let q := y 2 - y 1
  let r := y 3 - y 2
  let s := y 4 - y 3
  have hp' : p = y 1 - y 0 := rfl
  have hq' : q = y 2 - y 1 := rfl
  have hr' : r = y 3 - y 2 := rfl
  have hs' : s = y 4 - y 3 := rfl
  have he1 : y 1 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p,p+q,p+q+r,p+q+r+s] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_01234 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_01243 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 1) (h2 : y 1 ≤ y 2)
    (h3 : y 2 ≤ y 4) (h4 : y 4 ≤ y 3) :
    0 ≤ signedPotential y := by
  let p := y 1 - y 0
  let q := y 2 - y 1
  let r := y 4 - y 2
  let s := y 3 - y 4
  have hp' : p = y 1 - y 0 := rfl
  have hq' : q = y 2 - y 1 := rfl
  have hr' : r = y 4 - y 2 := rfl
  have hs' : s = y 3 - y 4 := rfl
  have he1 : y 1 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p,p+q,p+q+r+s,p+q+r] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_01243 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_01324 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 1) (h2 : y 1 ≤ y 3)
    (h3 : y 3 ≤ y 2) (h4 : y 2 ≤ y 4) :
    0 ≤ signedPotential y := by
  let p := y 1 - y 0
  let q := y 3 - y 1
  let r := y 2 - y 3
  let s := y 4 - y 2
  have hp' : p = y 1 - y 0 := rfl
  have hq' : q = y 3 - y 1 := rfl
  have hr' : r = y 2 - y 3 := rfl
  have hs' : s = y 4 - y 2 := rfl
  have he1 : y 1 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p,p+q+r,p+q,p+q+r+s] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_01324 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_01342 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 1) (h2 : y 1 ≤ y 3)
    (h3 : y 3 ≤ y 4) (h4 : y 4 ≤ y 2) :
    0 ≤ signedPotential y := by
  let p := y 1 - y 0
  let q := y 3 - y 1
  let r := y 4 - y 3
  let s := y 2 - y 4
  have hp' : p = y 1 - y 0 := rfl
  have hq' : q = y 3 - y 1 := rfl
  have hr' : r = y 4 - y 3 := rfl
  have hs' : s = y 2 - y 4 := rfl
  have he1 : y 1 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p,p+q+r+s,p+q,p+q+r] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_01342 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_01423 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 1) (h2 : y 1 ≤ y 4)
    (h3 : y 4 ≤ y 2) (h4 : y 2 ≤ y 3) :
    0 ≤ signedPotential y := by
  let p := y 1 - y 0
  let q := y 4 - y 1
  let r := y 2 - y 4
  let s := y 3 - y 2
  have hp' : p = y 1 - y 0 := rfl
  have hq' : q = y 4 - y 1 := rfl
  have hr' : r = y 2 - y 4 := rfl
  have hs' : s = y 3 - y 2 := rfl
  have he1 : y 1 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p,p+q+r,p+q+r+s,p+q] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_01423 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_01432 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 1) (h2 : y 1 ≤ y 4)
    (h3 : y 4 ≤ y 3) (h4 : y 3 ≤ y 2) :
    0 ≤ signedPotential y := by
  let p := y 1 - y 0
  let q := y 4 - y 1
  let r := y 3 - y 4
  let s := y 2 - y 3
  have hp' : p = y 1 - y 0 := rfl
  have hq' : q = y 4 - y 1 := rfl
  have hr' : r = y 3 - y 4 := rfl
  have hs' : s = y 2 - y 3 := rfl
  have he1 : y 1 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p,p+q+r+s,p+q+r,p+q] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_01432 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_02134 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 2) (h2 : y 2 ≤ y 1)
    (h3 : y 1 ≤ y 3) (h4 : y 3 ≤ y 4) :
    0 ≤ signedPotential y := by
  let p := y 2 - y 0
  let q := y 1 - y 2
  let r := y 3 - y 1
  let s := y 4 - y 3
  have hp' : p = y 2 - y 0 := rfl
  have hq' : q = y 1 - y 2 := rfl
  have hr' : r = y 3 - y 1 := rfl
  have hs' : s = y 4 - y 3 := rfl
  have he1 : y 1 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q,p,p+q+r,p+q+r+s] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_02134 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_02143 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 2) (h2 : y 2 ≤ y 1)
    (h3 : y 1 ≤ y 4) (h4 : y 4 ≤ y 3) :
    0 ≤ signedPotential y := by
  let p := y 2 - y 0
  let q := y 1 - y 2
  let r := y 4 - y 1
  let s := y 3 - y 4
  have hp' : p = y 2 - y 0 := rfl
  have hq' : q = y 1 - y 2 := rfl
  have hr' : r = y 4 - y 1 := rfl
  have hs' : s = y 3 - y 4 := rfl
  have he1 : y 1 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q,p,p+q+r+s,p+q+r] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_02143 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_02314 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 2) (h2 : y 2 ≤ y 3)
    (h3 : y 3 ≤ y 1) (h4 : y 1 ≤ y 4) :
    0 ≤ signedPotential y := by
  let p := y 2 - y 0
  let q := y 3 - y 2
  let r := y 1 - y 3
  let s := y 4 - y 1
  have hp' : p = y 2 - y 0 := rfl
  have hq' : q = y 3 - y 2 := rfl
  have hr' : r = y 1 - y 3 := rfl
  have hs' : s = y 4 - y 1 := rfl
  have he1 : y 1 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q+r,p,p+q,p+q+r+s] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_02314 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_02341 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 2) (h2 : y 2 ≤ y 3)
    (h3 : y 3 ≤ y 4) (h4 : y 4 ≤ y 1) :
    0 ≤ signedPotential y := by
  let p := y 2 - y 0
  let q := y 3 - y 2
  let r := y 4 - y 3
  let s := y 1 - y 4
  have hp' : p = y 2 - y 0 := rfl
  have hq' : q = y 3 - y 2 := rfl
  have hr' : r = y 4 - y 3 := rfl
  have hs' : s = y 1 - y 4 := rfl
  have he1 : y 1 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q+r+s,p,p+q,p+q+r] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_02341 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_02413 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 2) (h2 : y 2 ≤ y 4)
    (h3 : y 4 ≤ y 1) (h4 : y 1 ≤ y 3) :
    0 ≤ signedPotential y := by
  let p := y 2 - y 0
  let q := y 4 - y 2
  let r := y 1 - y 4
  let s := y 3 - y 1
  have hp' : p = y 2 - y 0 := rfl
  have hq' : q = y 4 - y 2 := rfl
  have hr' : r = y 1 - y 4 := rfl
  have hs' : s = y 3 - y 1 := rfl
  have he1 : y 1 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q+r,p,p+q+r+s,p+q] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_02413 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_02431 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 2) (h2 : y 2 ≤ y 4)
    (h3 : y 4 ≤ y 3) (h4 : y 3 ≤ y 1) :
    0 ≤ signedPotential y := by
  let p := y 2 - y 0
  let q := y 4 - y 2
  let r := y 3 - y 4
  let s := y 1 - y 3
  have hp' : p = y 2 - y 0 := rfl
  have hq' : q = y 4 - y 2 := rfl
  have hr' : r = y 3 - y 4 := rfl
  have hs' : s = y 1 - y 3 := rfl
  have he1 : y 1 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q+r+s,p,p+q+r,p+q] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_02431 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_03124 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 3) (h2 : y 3 ≤ y 1)
    (h3 : y 1 ≤ y 2) (h4 : y 2 ≤ y 4) :
    0 ≤ signedPotential y := by
  let p := y 3 - y 0
  let q := y 1 - y 3
  let r := y 2 - y 1
  let s := y 4 - y 2
  have hp' : p = y 3 - y 0 := rfl
  have hq' : q = y 1 - y 3 := rfl
  have hr' : r = y 2 - y 1 := rfl
  have hs' : s = y 4 - y 2 := rfl
  have he1 : y 1 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q,p+q+r,p,p+q+r+s] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_03124 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_03142 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 3) (h2 : y 3 ≤ y 1)
    (h3 : y 1 ≤ y 4) (h4 : y 4 ≤ y 2) :
    0 ≤ signedPotential y := by
  let p := y 3 - y 0
  let q := y 1 - y 3
  let r := y 4 - y 1
  let s := y 2 - y 4
  have hp' : p = y 3 - y 0 := rfl
  have hq' : q = y 1 - y 3 := rfl
  have hr' : r = y 4 - y 1 := rfl
  have hs' : s = y 2 - y 4 := rfl
  have he1 : y 1 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q,p+q+r+s,p,p+q+r] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_03142 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_03214 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 3) (h2 : y 3 ≤ y 2)
    (h3 : y 2 ≤ y 1) (h4 : y 1 ≤ y 4) :
    0 ≤ signedPotential y := by
  let p := y 3 - y 0
  let q := y 2 - y 3
  let r := y 1 - y 2
  let s := y 4 - y 1
  have hp' : p = y 3 - y 0 := rfl
  have hq' : q = y 2 - y 3 := rfl
  have hr' : r = y 1 - y 2 := rfl
  have hs' : s = y 4 - y 1 := rfl
  have he1 : y 1 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q+r,p+q,p,p+q+r+s] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_03214 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_03241 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 3) (h2 : y 3 ≤ y 2)
    (h3 : y 2 ≤ y 4) (h4 : y 4 ≤ y 1) :
    0 ≤ signedPotential y := by
  let p := y 3 - y 0
  let q := y 2 - y 3
  let r := y 4 - y 2
  let s := y 1 - y 4
  have hp' : p = y 3 - y 0 := rfl
  have hq' : q = y 2 - y 3 := rfl
  have hr' : r = y 4 - y 2 := rfl
  have hs' : s = y 1 - y 4 := rfl
  have he1 : y 1 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q+r+s,p+q,p,p+q+r] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_03241 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_03412 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 3) (h2 : y 3 ≤ y 4)
    (h3 : y 4 ≤ y 1) (h4 : y 1 ≤ y 2) :
    0 ≤ signedPotential y := by
  let p := y 3 - y 0
  let q := y 4 - y 3
  let r := y 1 - y 4
  let s := y 2 - y 1
  have hp' : p = y 3 - y 0 := rfl
  have hq' : q = y 4 - y 3 := rfl
  have hr' : r = y 1 - y 4 := rfl
  have hs' : s = y 2 - y 1 := rfl
  have he1 : y 1 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q+r,p+q+r+s,p,p+q] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_03412 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_03421 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 3) (h2 : y 3 ≤ y 4)
    (h3 : y 4 ≤ y 2) (h4 : y 2 ≤ y 1) :
    0 ≤ signedPotential y := by
  let p := y 3 - y 0
  let q := y 4 - y 3
  let r := y 2 - y 4
  let s := y 1 - y 2
  have hp' : p = y 3 - y 0 := rfl
  have hq' : q = y 4 - y 3 := rfl
  have hr' : r = y 2 - y 4 := rfl
  have hs' : s = y 1 - y 2 := rfl
  have he1 : y 1 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q+r+s,p+q+r,p,p+q] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_03421 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_04123 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 4) (h2 : y 4 ≤ y 1)
    (h3 : y 1 ≤ y 2) (h4 : y 2 ≤ y 3) :
    0 ≤ signedPotential y := by
  let p := y 4 - y 0
  let q := y 1 - y 4
  let r := y 2 - y 1
  let s := y 3 - y 2
  have hp' : p = y 4 - y 0 := rfl
  have hq' : q = y 1 - y 4 := rfl
  have hr' : r = y 2 - y 1 := rfl
  have hs' : s = y 3 - y 2 := rfl
  have he1 : y 1 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q,p+q+r,p+q+r+s,p] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_04123 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_04132 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 4) (h2 : y 4 ≤ y 1)
    (h3 : y 1 ≤ y 3) (h4 : y 3 ≤ y 2) :
    0 ≤ signedPotential y := by
  let p := y 4 - y 0
  let q := y 1 - y 4
  let r := y 3 - y 1
  let s := y 2 - y 3
  have hp' : p = y 4 - y 0 := rfl
  have hq' : q = y 1 - y 4 := rfl
  have hr' : r = y 3 - y 1 := rfl
  have hs' : s = y 2 - y 3 := rfl
  have he1 : y 1 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q,p+q+r+s,p+q+r,p] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_04132 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_04213 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 4) (h2 : y 4 ≤ y 2)
    (h3 : y 2 ≤ y 1) (h4 : y 1 ≤ y 3) :
    0 ≤ signedPotential y := by
  let p := y 4 - y 0
  let q := y 2 - y 4
  let r := y 1 - y 2
  let s := y 3 - y 1
  have hp' : p = y 4 - y 0 := rfl
  have hq' : q = y 2 - y 4 := rfl
  have hr' : r = y 1 - y 2 := rfl
  have hs' : s = y 3 - y 1 := rfl
  have he1 : y 1 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q+r,p+q,p+q+r+s,p] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_04213 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_04231 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 4) (h2 : y 4 ≤ y 2)
    (h3 : y 2 ≤ y 3) (h4 : y 3 ≤ y 1) :
    0 ≤ signedPotential y := by
  let p := y 4 - y 0
  let q := y 2 - y 4
  let r := y 3 - y 2
  let s := y 1 - y 3
  have hp' : p = y 4 - y 0 := rfl
  have hq' : q = y 2 - y 4 := rfl
  have hr' : r = y 3 - y 2 := rfl
  have hs' : s = y 1 - y 3 := rfl
  have he1 : y 1 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q+r+s,p+q,p+q+r,p] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_04231 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_04312 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 4) (h2 : y 4 ≤ y 3)
    (h3 : y 3 ≤ y 1) (h4 : y 1 ≤ y 2) :
    0 ≤ signedPotential y := by
  let p := y 4 - y 0
  let q := y 3 - y 4
  let r := y 1 - y 3
  let s := y 2 - y 1
  have hp' : p = y 4 - y 0 := rfl
  have hq' : q = y 3 - y 4 := rfl
  have hr' : r = y 1 - y 3 := rfl
  have hs' : s = y 2 - y 1 := rfl
  have he1 : y 1 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q+r,p+q+r+s,p+q,p] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_04312 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc

private theorem ordered_04321 (y : Fin 5 → ℝ)
    (h1 : y 0 ≤ y 4) (h2 : y 4 ≤ y 3)
    (h3 : y 3 ≤ y 2) (h4 : y 2 ≤ y 1) :
    0 ≤ signedPotential y := by
  let p := y 4 - y 0
  let q := y 3 - y 4
  let r := y 2 - y 3
  let s := y 1 - y 2
  have hp' : p = y 4 - y 0 := rfl
  have hq' : q = y 3 - y 4 := rfl
  have hr' : r = y 2 - y 3 := rfl
  have hs' : s = y 1 - y 2 := rfl
  have he1 : y 1 = y 0 + (p+q+r+s) := by linarith only [hp',hq',hr',hs']
  have he2 : y 2 = y 0 + (p+q+r) := by linarith only [hp',hq',hr',hs']
  have he3 : y 3 = y 0 + (p+q) := by linarith only [hp',hq',hr',hs']
  have he4 : y 4 = y 0 + (p) := by linarith only [hp',hq',hr',hs']
  let t := y 0
  have hY : y = (fun i => t + (![0,p+q+r+s,p+q+r,p+q,p] : Fin 5 → ℝ) i) := by
    funext i
    fin_cases i
    · simp [t]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  rw [hY, signedPotential_translate]
  have hc := chamber_04321 p q r s (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
  unfold signedPotential
  rw [(vecDiffSum _ _ _ _ _ _).1, (vecDiffSum _ _ _ _ _ _).2]
  exact hc


private theorem finite_order_cover :
    ∀ p : Fin 5 → Fin 5, Function.Injective p → p 0 = 0 →
      (p = ![0,1,2,3,4]) ∨
      (p = ![0,1,2,4,3]) ∨
      (p = ![0,1,3,2,4]) ∨
      (p = ![0,1,3,4,2]) ∨
      (p = ![0,1,4,2,3]) ∨
      (p = ![0,1,4,3,2]) ∨
      (p = ![0,2,1,3,4]) ∨
      (p = ![0,2,1,4,3]) ∨
      (p = ![0,2,3,1,4]) ∨
      (p = ![0,2,3,4,1]) ∨
      (p = ![0,2,4,1,3]) ∨
      (p = ![0,2,4,3,1]) ∨
      (p = ![0,3,1,2,4]) ∨
      (p = ![0,3,1,4,2]) ∨
      (p = ![0,3,2,1,4]) ∨
      (p = ![0,3,2,4,1]) ∨
      (p = ![0,3,4,1,2]) ∨
      (p = ![0,3,4,2,1]) ∨
      (p = ![0,4,1,2,3]) ∨
      (p = ![0,4,1,3,2]) ∨
      (p = ![0,4,2,1,3]) ∨
      (p = ![0,4,2,3,1]) ∨
      (p = ![0,4,3,1,2]) ∨
      (p = ![0,4,3,2,1]) := by decide +kernel

private theorem signedPotential_nonneg (y : Fin 5 → ℝ) : 0 ≤ signedPotential y := by
  let shift := Tuple.sort y 0
  let z : Fin 5 → ℝ := fun i => y (i+shift)
  let p : Fin 5 ≃ Fin 5 := (Tuple.sort y).trans (Equiv.addRight shift).symm
  have h0 : p 0 = 0 := by
    change (Equiv.addRight shift).symm shift = 0
    apply (Equiv.addRight shift).injective
    rw [Equiv.apply_symm_apply]
    exact (zero_add shift).symm
  have hmono : Monotone (z ∘ p) := by
    have hs : z ∘ p = y ∘ Tuple.sort y := by
      funext i
      change y ((Equiv.addRight shift) ((Equiv.addRight shift).symm (Tuple.sort y i))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hs]
    exact Tuple.monotone_sort y
  have hz : 0 ≤ signedPotential z := by
    have hp := finite_order_cover p p.injective h0
    
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
    · apply ordered_01234 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_01243 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_01324 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_01342 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_01423 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_01432 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_02134 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_02143 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_02314 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_02341 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_02413 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_02431 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_03124 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_03142 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_03214 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_03241 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_03412 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_03421 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_04123 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_04132 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_04213 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_04231 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_04312 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
    · apply ordered_04321 z
      · have h := hmono (show (0:Fin 5) ≤ 1 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (1:Fin 5) ≤ 2 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (2:Fin 5) ≤ 3 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
      · have h := hmono (show (3:Fin 5) ≤ 4 by decide)
        rw [Function.comp_apply, Function.comp_apply, hp] at h
        exact h
  exact (signedPotential_rotate y shift) ▸ hz

theorem five_signed_quadratic (u : Fin 5 → ℝ) (hu : ∑ i,u i = 0) : 0 ≤ fiveSignedQ u := by
  let y : Fin 5 → ℝ := ![0,u 0,u 0 + u 1,u 0 + u 1 + u 2,u 0 + u 1 + u 2 + u 3]
  have hu' : u 0 + u 1 + u 2 + u 3 + u 4 = 0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hu
  have h (i : Fin 5) : y (i+1)-y i = u i := by
    fin_cases i <;> dsimp [y]
    all_goals try ring
    linarith only [hu']
  have h₂ (i : Fin 5) : y (i+2)-y i = u i+u (i+1) := by
    rw [← h i, ← h (i+1)]
    rw [show i+(2:Fin 5) = (i+1)+1 by rw [add_assoc]; rfl]
    ring
  have hh := signedPotential_nonneg y
  simpa only [signedPotential,h,h₂,fiveSignedQ] using hh

end EB93
