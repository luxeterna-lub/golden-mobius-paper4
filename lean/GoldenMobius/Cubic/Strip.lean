module
public import GoldenMobius.Cubic.Embedding
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset

theorem narrow_strip (m D' B E d R : ℝ) (hm : 100 ≤ m) (hd : 1.834 < D')
    (hb : 0.42 < B) (he : 0 < E) (hu : m*E^2 < 0.172)
    (hn : 0 ≤ d) (h1 : B*E*d ≤ R) (h2 : (2+B)*E*d-d^2 ≤ R)
    (h3 : D'*m*R ≤ 5*E^3) : m^2*d < 0.195 := by
  have he' : E ≤ 0.0415 := by nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg E)]
  have hp : 180 ≤ D'*m := by nlinarith
  have ed := mul_nonneg he.le hn
  have g : 0.42*(E*d) ≤ R := by linarith [mul_le_mul_of_nonneg_right hb.le ed]
  have a := mul_le_mul_of_nonneg_left g (by linarith : 0 ≤ D'*m)
  have b := mul_le_mul_of_nonneg_right hp ed
  have c := mul_le_mul_of_nonneg_right he' (sq_nonneg E)
  have l : d ≤ 0.003*E := by
    apply le_of_mul_le_mul_left _ he
    linarith
  have g' : 2.417*E*d ≤ R := by
    linarith [mul_le_mul_of_nonneg_right hb.le ed,mul_le_mul_of_nonneg_right l hn]
  have r : 2.417*D'*m*d ≤ 5*E^2 := by
    apply le_of_mul_le_mul_left _ he
    linarith only [h3,mul_le_mul_of_nonneg_left g' (by linarith : 0 ≤ D'*m)]
  linarith only [hu,mul_le_mul_of_nonneg_left r (show 0 ≤ m by linarith),
    mul_le_mul_of_nonneg_right hd.le (show 0 ≤ m^2*d by positivity)]

theorem corner {t : ℝ} (h : Plastic t) (m e f : ℝ) (hm : 100 ≤ m)
    (hu : m*(max |e| |f|)^2 < 0.172) (hU : m*D t*K t*(max |e| |f|)^2 ≤ 1)
    (hN : 1 ≤ (m*D t+e+t^2*f)*ellipse t e f) :
    let Q := ellipse t e f
    let L := m*D t+e+t^2*f
    m^2*|e-f| < 0.195 ∧ |L^2*(e-f)| < 0.68 ∧ 0 < Q ∧ m*Q*D t ≤ 1 := by
  intro Q L
  let E := max |e| |f|
  let d := |e-f|
  change m*E^2 < _ at hu
  change m*D t*K t*E^2 ≤ _ at hU
  change 1 ≤ L*Q at hN
  obtain ⟨l,u,b,k,w⟩ := constants h
  have hp : 0 < m := by linarith
  have hd : 0 < D t := by linarith
  have hn : 0 ≤ E := (abs_nonneg _).trans (le_max_left _ _)
  have he : E ≤ 0.0415 := by nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg E)]
  have ee : |e| ≤ E := le_max_left _ _
  have ff : |f| ≤ E := le_max_right _ _
  have ef : |e+t^2*f| ≤ (1+t^2)*E := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
    linarith [mul_le_mul_of_nonneg_left ff (sq_nonneg t)]
  have ef' : |e+t^2*f| ≤ 0.09 := by
    nlinarith [h.hi,h.lo,mul_le_mul_of_nonneg_left he (sq_nonneg t)]
  have lp : 0 < L := by unfold L; nlinarith [(abs_le.mp ef').1]
  have ll : L < 1.836*m := by unfold L; nlinarith [(abs_le.mp ef').2]
  have qp : 0 < Q := pos_of_mul_pos_right (by linarith : 0 < L*Q) lp.le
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
    unfold L at hN
    linarith only [hU,hN,a,congrArg (fun z => z*E^3) C]
  obtain ⟨a1,a2⟩ := box_gap h e f
  have nr : m^2*d < 0.195 := narrow_strip _ _ _ _ _ _ hm l b ep hu (abs_nonneg _) a1 a2 cc
  refine ⟨nr,?_,qp,?_⟩
  · rw [abs_mul,abs_of_nonneg (sq_nonneg L)]
    change L^2*d < _
    linarith only [nr,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lp.le ll.le 2) (show 0 ≤ d from abs_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left qb (mul_pos hp hd).le,hU]

theorem complex_cap {t : ℝ} (h : Plastic t) (m Q r : ℝ) (hm : 100 ≤ m)
    (hd : m^2*|r| < 0.195) (hq : 0 < Q) (hn : m*Q*D t ≤ 1) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ U^2*D t ≤ K t ∧ V ≤ U+11/100000000 ∧
    V < 1.3177 ∧ Q^2*(r^2+(3*(t-t^2)+2)*m*r+m^2*(D t*K t)) ≤ V^2 := by
  obtain ⟨l,u⟩ := plastic_bounds h
  obtain ⟨a,b,_,c,d⟩ := constants h
  have hp : 0 < m := by linarith
  have hd' : 0 < D t := by linarith
  have hk := K_pos h
  let W := √(D t*K t)
  have hw : W^2 = D t*K t := sq_sqrt (by positivity)
  have hw' : 2 < W := by nlinarith [show 0 ≤ W from sqrt_nonneg _]
  let U := m*Q*W
  have hu : U^2*D t ≤ K t := by
    unfold U
    rw [mul_pow,hw]
    have p := pow_le_pow_left₀ (by positivity) hn 2
    linarith only [mul_le_mul_of_nonneg_right p hk.le]
  have h0 : 0 ≤ U := by unfold U W; positivity
  have h1 : m*Q < 0.55 := by nlinarith [mul_pos hp hq]
  have rem : Q*|r| < 11/100000000 := by
    have h2 := mul_le_mul h1.le hd.le (show 0 ≤ m^2*|r| by positivity) (by norm_num)
    have h3 : 1000000 ≤ m^3 := by
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hm 3)
    linarith only [h2,mul_le_mul_of_nonneg_right h3 (show 0 ≤ Q*|r| by positivity)]
  have Ucap : U < 1.31766 := by
    have kn : K t < 1.31766^2*D t := by rw [d_eq h]; unfold K; nlinarith
    by_contra! e
    linarith only [kn,hu,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) e 2) hd'.le]
  refine ⟨U,U+Q*|r|,h0,by positivity,hu,by linarith,by linarith,?_⟩
  have H : (3*(t-t^2)+2)*r ≤ 2*W*|r| := by
    have ht : 0 ≤ 3*(t-t^2)+2 := by nlinarith
    have ht' : 3*(t-t^2)+2 ≤ 2*W := by nlinarith
    exact (mul_le_mul_of_nonneg_left (le_abs_self r) ht).trans
      (mul_le_mul_of_nonneg_right ht' (abs_nonneg _))
  unfold U
  rw [← hw]
  linarith only [mul_le_mul_of_nonneg_left H (show 0 ≤ Q^2*m by positivity),
    congrArg (fun x => Q^2*x) (sq_abs r)]
end GoldenMobius