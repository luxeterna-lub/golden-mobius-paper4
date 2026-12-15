module
public import GoldenMobius.Cubic.Sharp
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset

set_option maxHeartbeats 900000 in
theorem small_coefficient {t : ℝ} (h : Plastic t) (m e f : ℝ) (hm : 100 ≤ m)
    (he : max |e| |f| ≤ 0.05) (hu : m*(max |e| |f|)^2 < 0.172)
    (hU : m*D t*K t*(max |e| |f|)^2 ≤ 1)
    (hN : 1 ≤ (m*D t+e+t^2*f)*ellipse t e f) :
    |m*ellipse t e f+(e-f)*(m^2*D t+m*(3*t^2-1)*f+f^2)-0.5| < 0.5 := by
  let E := max |e| |f|
  let Q := ellipse t e f
  let d := |e-f|
  change E ≤ _ at he
  change m*E^2 < _ at hu
  change m*D t*K t*E^2 ≤ _ at hU
  change 1 ≤ _*Q at hN
  obtain ⟨l,u,b,k,w⟩ := constants h
  have hp : 0 < m := by linarith
  have hd : 0 < D t := by linarith
  have hn : 0 ≤ E := (abs_nonneg _).trans (le_max_left _ _)
  have ee : |e| ≤ E := le_max_left _ _
  have ff : |f| ≤ E := le_max_right _ _
  have ef : |e+t^2*f| ≤ (1+t^2)*E := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
    linarith [mul_le_mul_of_nonneg_left ff (sq_nonneg t)]
  have ef' : |e+t^2*f| ≤ 0.1 := by nlinarith [h.hi,h.lo,mul_le_mul_of_nonneg_left he (sq_nonneg t)]
  have lp : 0 < m*D t+e+t^2*f := by nlinarith [(abs_le.mp ef').1]
  have qp : 0 < Q := pos_of_mul_pos_right (by linarith : 0 < (m*D t+e+t^2*f)*Q) lp.le
  have qb : Q ≤ K t*E^2 := ellipse_box t e f E h.lo h.hi ee ff
  have ep : 0 < E := by
    rcases hn.eq_or_lt with hz|hz
    · rw [← hz] at qb; nlinarith
    exact hz
  have C : (1+t^2)*K t = 5 := by
    unfold K
    linear_combination (2-t)*h.eq
  have cc : D t*m*(K t*E^2-Q) ≤ 5*E^3 := by
    have a := mul_le_mul (abs_le.mp ef).2 qb qp.le (by positivity)
    linarith only [hU,hN,a,congrArg (fun z => z*E^3) C]
  obtain ⟨a1,a2⟩ := box_gap h e f
  have nr : D t*m^2*d < 0.4 := narrow _ _ _ _ _ _ hm l b ep he hu (abs_nonneg _) a1 a2 cc
  have ql : 0.5 < m*Q := by
    have hl : m*D t+e+t^2*f < 2*m := by nlinarith [(abs_le.mp ef').2]
    linarith [mul_lt_mul_of_pos_right hl qp]
  have qu : m*Q < 0.55 := by
    linarith only [mul_le_mul_of_nonneg_left qb hp.le,
      mul_lt_mul_of_pos_right k (show 0 < m*E^2 by positivity),hu]
  have F := ff.trans he
  have U : |3*t^2-1| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have mm : |m^2*D t+m*(3*t^2-1)*f+f^2| ≤ 1.05*(D t*m^2) := by
    have V : |m*(3*t^2-1)*f| ≤ m*0.05 := by
      rw [abs_mul,abs_mul,abs_of_pos hp]
      exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_left U hp.le) F (abs_nonneg _) hp.le
    apply (abs_add_le ..).trans
    have W := abs_add_le (m^2*D t) (m*(3*t^2-1)*f)
    rw [abs_of_nonneg (by positivity : 0 ≤ m^2*D t)] at W
    rw [abs_of_nonneg (sq_nonneg f)]
    have F2 : f^2 ≤ 0.0025 := by nlinarith [(abs_le.mp F).1,(abs_le.mp F).2]
    nlinarith [mul_le_mul_of_nonneg_right l.le (sq_nonneg m)]
  have A := mul_le_mul_of_nonneg_left mm (abs_nonneg (e-f))
  rw [← abs_mul] at A
  change _ ≤ d*_ at A
  change |m*Q+_ - _| < _
  rw [abs_lt]
  constructor <;> linarith only [ql,qu,nr,(abs_le.mp A).1,(abs_le.mp A).2]

theorem strict_product {t : ℝ} (h : Plastic t) (n : ℕ) (hn : 0 < n) :
    1 < (n:ℝ)*D t*K t*(err t (t^2) n)^2 := by
  by_contra! bad
  let m : ℝ := n
  let p := round (m*t)
  let q := round (m*t^2)
  let e := (p:ℝ)-m*t
  let f := (q:ℝ)-m*t^2
  let E := max |e| |f|
  have eq : err t (t^2) n = E := by
    unfold err near E e f p q m
    rw [abs_sub_comm ((n:ℝ)*t),abs_sub_comm ((n:ℝ)*t^2)]
  have hu : m*E^2 < 0.172 := by
    rw [eq] at bad
    change m*D t*K t*E^2 ≤ 1 at bad
    linarith [mul_le_mul_of_nonneg_right (constants h).2.2.2.2.le (show 0 ≤ m*E^2 by unfold m; positivity)]
  by_cases hs : n < 100
  · have a := small_check h n hn hs
    rw [eq] at a
    exact hu.not_ge a.le
  have hm : 100 ≤ m := by unfold m; exact_mod_cast (show 100 ≤ n by omega)
  have he : E ≤ 0.05 := by nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg E)]
  have he' := abs_le.mp (show |e| ≤ 0.05 from (le_max_left _ _).trans he)
  have hf' := abs_le.mp (show |f| ≤ 0.05 from (le_max_right _ _).trans he)
  have lp : 0 ≤ m*D t+e+t^2*f := by
    nlinarith [(constants h).1,mul_le_mul_of_nonneg_left hf'.1 (sq_nonneg t),h.lo,h.hi,he'.1]
  have qp : 0 ≤ ellipse t e f := by
    have a : 0 ≤ 1-t^2 := by nlinarith [h.lo,h.hi]
    unfold ellipse
    nlinarith [mul_nonneg a (sq_nonneg (e+f)),mul_nonneg (sq_nonneg t) (sq_nonneg e),
      mul_nonneg (sq_nonneg t) (sq_nonneg f),mul_nonneg h.lo (sq_nonneg f),
      sq_nonneg e,sq_nonneg f]
  have hw : (1:ℤ) ≤ |cubic (n:ℤ) p q| := by
    have := abs_pos.mpr (norm_ne _ hn p q)
    omega
  have hw' : (1:ℝ) ≤ |cubic m p q| := by
    unfold cubic at hw ⊢
    unfold m
    exact_mod_cast hw
  rw [factor t _ _ _ h.eq,show m*t+p+q*t^2 = m*D t+e+t^2*f by unfold D e f;ring,
    abs_of_nonneg (mul_nonneg lp qp)] at hw'
  rw [eq] at bad
  have hh : |coeff m p q-0.5| < 0.5 := by
    rw [coeff_eq h]
    exact small_coefficient h m e f hm he hu bad hw'
  have cc : coeff m p q = ((coeff (n:ℤ) p q:ℤ):ℝ) := by unfold coeff m; push_cast; rfl
  rw [cc,abs_lt] at hh
  rcases le_or_gt (coeff (n:ℤ) p q) 0 with h0|h0
  · linarith [show ((coeff (n:ℤ) p q:ℤ):ℝ) ≤ 0 by exact_mod_cast h0]
  linarith [show (1:ℝ) ≤ ((coeff (n:ℤ) p q:ℤ):ℝ) by
    exact_mod_cast (show 1 ≤ coeff (n:ℤ) p q by omega)]

theorem strict_all {t : ℝ} (h : Plastic t) (n : ℕ) (hn : 0 < n) :
    1/√(8*t^2+7*t-4) < √n*err t (t^2) n := by
  have hp : 0 < D t*K t := by linarith [(constants h).2.2.2.2]
  have hz : 0 ≤ err t (t^2) n := (near_nn _).trans (le_max_left _ _)
  rw [← dk h,div_lt_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt hp.le,sq_sqrt (by positivity)]
  linarith [strict_product h n hn]
end GoldenMobius