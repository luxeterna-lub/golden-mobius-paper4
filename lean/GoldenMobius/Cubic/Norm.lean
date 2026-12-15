module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! Paper IV, audit kernel. The sign convention is minus the column determinant.
No nearest-integer selector or asymptotic optimality is assumed by the norm lemma. -/
namespace GoldenMobius

def cubic {R : Type} [CommRing R] (m p q : R) : R :=
  m^3 - m^2*q - m*p^2 - 3*m*p*q + p^3 + p^2*q + 2*p*q^2 + q^3

private theorem parity (m p q : ℤ) (h : cubic m p q = 0) :
    m % 2 = 0 ∧ p % 2 = 0 ∧ q % 2 = 0 := by
  have aux : ∀ a b c : ZMod 2, cubic a b c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by decide
  have hz : cubic (m : ZMod 2) (p : ZMod 2) (q : ZMod 2) = 0 := by
    unfold cubic at h ⊢
    have hh := congrArg (fun z : ℤ => (z : ZMod 2)) h
    push_cast at hh
    exact hh
  obtain ⟨ha,hb,hc⟩ := aux _ _ _ hz
  exact ⟨Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mp ha),
    Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd p 2).mp hb),
    Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd q 2).mp hc)⟩

theorem norm_ne (n : ℕ) (hn : 0 < n) (p q : ℤ) :
    cubic (n : ℤ) p q ≠ 0 := by
  induction n using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    intro h
    obtain ⟨h1,h2,h3⟩ := parity _ _ _ h
    have hm : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by omega
    have hp : p = 2 * (p / 2) := by omega
    have hq : q = 2 * (q / 2) := by omega
    have scale : ∀ a b c : ℤ, cubic (2*a) (2*b) (2*c) = 8 * cubic a b c := by
      intros; unfold cubic; ring
    rw [hm, hp, hq, scale] at h
    apply ih (n/2) (by omega) (by omega) (p/2) (q/2)
    exact (mul_eq_zero.mp h).resolve_left (by decide)

def ellipse (t e f : ℝ) := e^2 + (1 - t^2)*e*f + (1+t)*f^2

theorem factor (t m p q : ℝ) (ht : t^3 + t^2 - 1 = 0) :
    cubic m p q = (m*t+p+q*t^2)*ellipse t (p-m*t) (q-m*t^2) := by
  unfold cubic ellipse
  linear_combination (-m^3 + m^2*q + m*p^2 + 3*m*p*q - p*q^2 - q^3 +
    t^3*(-m^2*q - m*p*q) + t^2*(-m^3 - m^2*p + m*p*q + m*q^2) +
    t*(-m*p^2 + m*q^2 + p*q^2)) * ht

theorem ellipse_box (t e f E : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : |e| ≤ E) (hf : |f| ≤ E) :
    ellipse t e f ≤ (3+t-t^2)*E^2 := by
  have h1 : 0 ≤ 1-t^2 := by nlinarith
  have h2 : 0 ≤ 1+t := by linarith
  have he2 : e^2 ≤ E^2 := by nlinarith [sq_abs e, abs_nonneg e]
  have hf2 : f^2 ≤ E^2 := by nlinarith [sq_abs f, abs_nonneg f]
  have h3 : e*f ≤ E^2 := by nlinarith [sq_nonneg (e-f)]
  unfold ellipse
  linarith [mul_le_mul_of_nonneg_left h3 h1, mul_le_mul_of_nonneg_left hf2 h2]

theorem bound_all (n : ℕ) (hn : 0 < n) (p q : ℤ) (t E : ℝ)
    (ht : t^3 + t^2 - 1 = 0) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (he : |(p:ℝ) - n*t| ≤ E) (hf : |(q:ℝ) - n*t^2| ≤ E) (hE : E ≤ 1/2) :
    1 ≤ (n:ℝ) * (2*t + t^4 + (1+t^2)/2) * (3+t-t^2) * E^2 := by
  let m : ℝ := n
  let e := (p:ℝ) - m*t
  let f := (q:ℝ) - m*t^2
  have hm : (1:ℝ) ≤ m := by
    unfold m
    exact_mod_cast (show 1 ≤ n by omega)
  have hw : (1:ℤ) ≤ |cubic (n:ℤ) p q| := by
    have := abs_pos.mpr (norm_ne n hn p q)
    omega
  have hw' : (1:ℝ) ≤ |cubic m (p:ℝ) (q:ℝ)| := by
    unfold cubic at hw ⊢
    unfold m
    exact_mod_cast hw
  rw [factor t _ _ _ ht, abs_mul] at hw'
  have h1 : 0 ≤ 1-t^2 := by nlinarith
  have hpos : 0 ≤ ellipse t e f := by
    unfold ellipse
    nlinarith [mul_nonneg h1 (sq_nonneg (e+f)), mul_nonneg (sq_nonneg t) (sq_nonneg e),
      mul_nonneg (sq_nonneg t) (sq_nonneg f), mul_nonneg ht0 (sq_nonneg f),
      sq_nonneg e, sq_nonneg f]
  change 1 ≤ _ * |ellipse t e f| at hw'
  rw [abs_of_nonneg hpos] at hw'
  have hb : |m*t + p + q*t^2| ≤ m * (2*t+t^4+(1+t^2)/2) := by
    have hm0 : 0 ≤ m := by linarith
    have he' : -(1/2:ℝ) ≤ (p:ℝ) - m*t ∧ (p:ℝ) - m*t ≤ 1/2 :=
      abs_le.mp (he.trans hE)
    have hf' : -(1/2:ℝ) ≤ (q:ℝ) - m*t^2 ∧ (q:ℝ) - m*t^2 ≤ 1/2 :=
      abs_le.mp (hf.trans hE)
    have hl := mul_le_mul_of_nonneg_right hf'.1 (sq_nonneg t)
    have hu := mul_le_mul_of_nonneg_right hf'.2 (sq_nonneg t)
    have hc := mul_le_mul_of_nonneg_right hm (sq_nonneg t)
    apply abs_le.mpr
    constructor <;> linarith [he'.1,he'.2,mul_nonneg hm0 ht0,mul_nonneg hm0 (show 0 ≤ t^4 by positivity)]
  have htop : 0 ≤ m * (2*t+t^4+(1+t^2)/2) := le_trans (abs_nonneg _) hb
  have hb' := mul_le_mul hb (ellipse_box t e f E ht0 ht1 he hf) hpos htop
  exact hw'.trans (by simpa only [m, mul_assoc] using hb')

-- The two overlapping exclusion intervals have radii 4/(9q(q+1))
-- and 4/(9r(r+1)). This is the cross-multiplied inequality.
theorem tail_overlap (q r : ℝ) (hq : 5 ≤ q) (hl : 5*q ≤ 2*r) (hu : 3*r ≤ 8*q) :
    9*(q+1)*(r+1) < 4*(r*(r+1)+q*(q+1)) := by
  have a : 25*(q+1) ≤ 12*r := by linarith
  have b : 15*(r+1) ≤ 43*q := by linarith
  have hp : 0 < (q+1)*(r+1) := by
    have : 0 < r := by linarith
    positivity
  linarith [mul_le_mul_of_nonneg_right a (show 0 ≤ r+1 by linarith),
    mul_le_mul_of_nonneg_right b (show 0 ≤ q+1 by linarith)]

theorem resonance (x y : ℝ) (h : x + y = 1) (k : ℤ) :
    k*x + k*y = (k : ℝ) := by rw [← mul_add,h,mul_one]

theorem film_boundary (a : ℝ) (ha : a ≠ 0) :
    3*a*a / (4*a^2 + a^2) = (3:ℝ)/5 := by
  apply (div_eq_iff (by positivity : 4*a^2 + a^2 ≠ 0)).2
  ring

-- Check only the final residue obstruction in T2c.
-- Coordinates are reduced using X^3 = 1 - X^2.
def mul3 (u v : ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 :=
  let (a,b,c) := u
  let (i,j,k) := v
  (a*i+b*k+c*j-c*k, a*j+b*i+c*k, a*k+b*j+c*i-b*k-c*j+c*k)

def residue (m p q : ZMod 3) :=
  mul3 (mul3 (p,m,q) (p,m,q)) (p-q,-m,m)

set_option maxHeartbeats 1200000 in
theorem obstruction : ∀ m p q : ZMod 3,
    residue m p q ≠ (0,0,1) ∧ residue m p q ≠ (0,0,-1) := by decide

end GoldenMobius
