module
public import GoldenMobius.Cubic.Strip
public import GoldenMobius.Cubic.Endings
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset

def Closing (t : ℝ) := ∀ (m p q : ℤ) (U V : ℝ), 0 ≤ U → 0 ≤ V → U^2*D t ≤ K t →
  V ≤ U+11/100000000 → V < 1.3177 → |ev t (lift3 (polyY m p q))| < 0.68 →
  conj2 t (lift3 (polyY m p q)) ≤ V^2 → ev t (lift3 (polyY m p q)) = 0

theorem gap_positive {t : ℝ} (h : Plastic t) : 0 < (1+t)*D t-K t := by
  rw [square_lock h]
  obtain ⟨l,r⟩ := plastic_bounds h
  exact sq_pos_of_pos (by nlinarith)

theorem square_close {t : ℝ} (h : Plastic t) : Closing t := by
  intro m p q U V hu hv hu' hv' _ hr hz
  obtain ⟨l,r⟩ := plastic_bounds h
  obtain ⟨d,e,_⟩ := constants h
  have H := RC1.short_cutoff t (D t) (K t) U V (by linarith) (by linarith)
    (by linarith) (by linarith) (RC1.square_gap t h.eq) hu' hu hv hv'
  exact ending_square h _ hr (hz.trans_lt H)

theorem mod3_close {t : ℝ} (h : Plastic t) : Closing t := by
  intro m p q U V _ hv _ _ v hr hz
  exact ending_mod3 h _ hr (by nlinarith) (residue_Y m p q)

theorem common_reduction {t : ℝ} (h : Plastic t) (finish : Closing t) (n : ℕ) (hn : 0 < n) :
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

  obtain ⟨dd,ry,qp',qD⟩ := corner h m e f hm hu bad hw'
  have R : (p:ℝ)-q-m*(t-t^2) = e-f := by unfold e f; ring
  have T : m*t+p+q*t^2 = m*D t+e+t^2*f := by unfold D e f;ring
  obtain ⟨U,V,h1,h2,h3,h4,h5,H⟩ := complex_cap h m (ellipse t e f) (e-f) hm dd qp' qD
  have H1 : |ev t (lift3 (polyY (n:ℤ) p q))| < 0.68 := by
    rw [lift_Y,Int.cast_natCast,y_real h]
    unfold m at T R
    rw [T,R]
    exact ry
  have H2 : conj2 t (lift3 (polyY (n:ℤ) p q)) ≤ V^2 := by
    rw [lift_Y,Int.cast_natCast,y_complex h]
    unfold m at R
    rw [R]
    exact H
  have Z := finish n p q U V h1 h2 h3 h4 h5 H1 H2
  rw [lift_Y,Int.cast_natCast,y_real h] at Z
  exact RC1.Y_nonzero n hn p q t h.eq Z

theorem by_square {t : ℝ} (h : Plastic t) (n : ℕ) (hn : 0 < n) :
    1 < (n:ℝ)*D t*K t*(err t (t^2) n)^2 := common_reduction h (square_close h) n hn
theorem by_mod3 {t : ℝ} (h : Plastic t) (n : ℕ) (hn : 0 < n) :
    1 < (n:ℝ)*D t*K t*(err t (t^2) n)^2 := common_reduction h (mod3_close h) n hn
end GoldenMobius