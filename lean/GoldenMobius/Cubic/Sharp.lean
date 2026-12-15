module
public import GoldenMobius.Cubic.Separation
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset

theorem dk {t : ℝ} (h : Plastic t) : D t*K t = 8*t^2+7*t-4 := by
  unfold D K
  linear_combination (-t^3+2*t^2+t-4)*h.eq
theorem square_lock {t : ℝ} (h : Plastic t) : (1+t)*D t-K t = (t-t^2)^2 := by
  unfold D K
  linear_combination (t^2-t+3)*h.eq
theorem d_eq {t : ℝ} (h : Plastic t) : D t = t^2+3*t-1 := by
  unfold D
  linear_combination (t-1)*h.eq
theorem constants {t : ℝ} (h : Plastic t) :
    1.834 < D t ∧ D t < 1.835 ∧ 0.42 < 1-t^2 ∧ K t < 3.186 ∧ 5.84 < D t*K t := by
  obtain ⟨l,u⟩ := plastic_bounds h
  rw [dk h,d_eq h]
  unfold K
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

def coeff {R : Type} [CommRing R] (m p q : R) :=
  m^3-4*m^2*q+m*p^2+2*m*q^2+p*q^2-q^3

theorem coeff_eq {t : ℝ} (h : Plastic t) (m p q : ℝ) :
    coeff m p q = m*ellipse t (p-m*t) (q-m*t^2) +
    ((p-m*t)-(q-m*t^2))*(m^2*D t+m*(3*t^2-1)*(q-m*t^2)+(q-m*t^2)^2) := by
  unfold coeff ellipse D
  linear_combination (m^3*t^3-2*m^3*t^2-m^3-2*m^2*q*t+4*m^2*q)*h.eq

theorem box_gap {t : ℝ} (h : Plastic t) (e f : ℝ) :
    let E := max |e| |f|
    let d := |e-f|
    (1-t^2)*E*d ≤ K t*E^2-ellipse t e f ∧
    (2+(1-t^2))*E*d-d^2 ≤ K t*E^2-ellipse t e f := by
  intro E d
  have A : e^2 ≤ E^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
  have B : f^2 ≤ E^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
  have C : E*d = E^2-e*f := by
    unfold E d
    rcases le_total |e| |f| with l|l
    · rw [max_eq_right l,← abs_mul,sq_abs,abs_of_nonpos] <;> nlinarith [sq_abs e,sq_abs f,
        abs_nonneg e,sq_nonneg (e-f)]
    · rw [max_eq_left l,← abs_mul,sq_abs,abs_of_nonneg] <;> nlinarith [sq_abs e,sq_abs f,
        abs_nonneg f,sq_nonneg (e-f)]
  have H := mul_le_mul_of_nonneg_left B h.lo
  have hd : d^2 = (e-f)^2 := sq_abs _
  unfold K ellipse
  constructor <;> linarith [congrArg (fun z => (1-t^2)*z) C]

theorem narrow (m D' B E d R : ℝ) (hm : 100 ≤ m) (hd : 1.834 < D')
    (hb : 0.42 < B) (he : 0 < E) (he' : E ≤ 0.05) (hu : m*E^2 < 0.172)
    (hn : 0 ≤ d) (h1 : B*E*d ≤ R) (h2 : (2+B)*E*d-d^2 ≤ R)
    (h3 : D'*m*R ≤ 5*E^3) : D'*m^2*d < 0.4 := by
  have hp : 180 ≤ D'*m := by nlinarith
  have ed := mul_nonneg he.le hn
  have g : 0.42*(E*d) ≤ R := by linarith [mul_le_mul_of_nonneg_right hb.le ed]
  have a := mul_le_mul_of_nonneg_left g (by linarith : 0 ≤ D'*m)
  have b := mul_le_mul_of_nonneg_right hp ed
  have c := mul_le_mul_of_nonneg_right he' (sq_nonneg E)
  have l : d ≤ 0.01*E := by
    apply le_of_mul_le_mul_left _ he
    linarith
  have g' : 2.4*E*d ≤ R := by
    linarith [mul_le_mul_of_nonneg_right hb.le ed,mul_le_mul_of_nonneg_right l hn]
  have r : 2.4*D'*m*d ≤ 5*E^2 := by
    apply le_of_mul_le_mul_left _ he
    linarith only [h3,mul_le_mul_of_nonneg_left g' (by linarith : 0 ≤ D'*m)]
  linarith only [hu,mul_le_mul_of_nonneg_left r (show 0 ≤ m by linarith)]

def lowerDigit (m a : ℕ) := min (m*a%100000) (100000-m*a%100000-m)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem digits : ∀ i : Fin 99, let m := i.val+1
    1720000000 < m*(max (lowerDigit m 75487) (lowerDigit m 56984))^2 := by decide

theorem digit_le (m a : ℕ) (x : ℝ) (lo : (a:ℝ) ≤ 100000*x) (hi : 100000*x ≤ a+1)
    (_hm : m ≤ 99) : (lowerDigit m a:ℝ) ≤ 100000*near (m*x) := by
  have h := Nat.mod_add_div (m*a) 100000
  have hn : ((m*a%100000:ℕ):ℝ)+100000*((m*a/100000:ℕ):ℝ) = m*(a:ℝ) := by exact_mod_cast h
  have A : (lowerDigit m a:ℝ) ≤ (m*a%100000:ℕ) := by exact_mod_cast min_le_left _ _
  by_cases hz : 100000 ≤ m*a%100000+m
  · have e : lowerDigit m a = 0 := by unfold lowerDigit; omega
    rw [e,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (near_nn _)
  have B : (lowerDigit m a:ℝ) + (m*a%100000:ℕ) + m ≤ 100000 := by
    exact_mod_cast (show lowerDigit m a + m*a%100000 + m ≤ 100000 by unfold lowerDigit; omega)
  have h1 := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) m)
  have h2 := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) m)
  have hr : 0 ≤ (m:ℝ) := by positivity
  have hl : 0 ≤ (lowerDigit m a:ℝ) := by positivity
  have hi' : 0 ≤ ((m*a/100000:ℕ):ℝ) := by positivity
  have hu := Int.floor_le (m*x)
  generalize (m*a/100000 : ℕ) = n at hn
  rcases le_or_gt (round (m*x)) (n:ℤ) with he|he
  · have z : (round (m*x):ℝ) ≤ (n:ℝ) := by simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr he
    unfold near
    linarith [le_abs_self ((m:ℝ)*x-round (m*x))]
  have z : (n:ℝ)+1 ≤ round (m*x) := by
    simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using (Int.cast_le (R := ℝ)).mpr (show (n:ℤ)+1 ≤ round (m*x) by omega)
  unfold near
  linarith [neg_le_abs ((m:ℝ)*x-round (m*x))]

theorem small_check {t : ℝ} (h : Plastic t) (m : ℕ) (hm : 0 < m) (hu : m < 100) :
    0.172 < m*(err t (t^2) m)^2 := by
  obtain ⟨l,u⟩ := plastic_bounds h
  have a := digit_le m 75487 t (by norm_num; linarith) (by norm_num; linarith) (by omega)
  have b := digit_le m 56984 (t^2) (by norm_num; nlinarith) (by norm_num; nlinarith) (by omega)
  have c := digits ⟨m-1,by omega⟩
  dsimp only at c
  rw [Nat.sub_add_cancel hm] at c
  let d := max (lowerDigit m 75487) (lowerDigit m 56984)
  have H : (1720000000:ℝ) < m*(d:ℝ)^2 := by exact_mod_cast c
  have hh : (d:ℝ) ≤ 100000*err t (t^2) m := by
    unfold d err
    rw [Nat.cast_max,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100000)]
    exact max_le_max a b
  linarith only [H,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2)
    (Nat.cast_nonneg (α := ℝ) m)]
end GoldenMobius