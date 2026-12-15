module
public import GoldenMobius.Cubic.Strict
public import GoldenMobius.Cubic.Bridge
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset

abbrev Coefs (R : Type) := R × R × R
def prod3 {R : Type} [CommRing R] (u v : Coefs R) : Coefs R :=
  let (a,b,c) := u
  let (d,e,f) := v
  (a*d+b*f+c*e-c*f,a*e+b*d+c*f,a*f+b*e+c*d-b*f-c*e+c*f)
def polyY {R : Type} [CommRing R] (m p q : R) :=
  prod3 (prod3 (p,m,q) (p,m,q)) (p-q,-m,m)
def lift3 {R : Type} [CommRing R] (u : Coefs ℤ) : Coefs R := (u.1,u.2.1,u.2.2)

theorem lift_prod {R : Type} [CommRing R] (u v : Coefs ℤ) :
    lift3 (R := R) (prod3 u v) = prod3 (lift3 u) (lift3 v) := by
  rcases u with ⟨a,b,c⟩
  rcases v with ⟨d,e,f⟩
  simp [prod3,lift3]

theorem lift_Y {R : Type} [CommRing R] (m p q : ℤ) :
    lift3 (R := R) (polyY m p q) = polyY (m:R) p q := by
  unfold polyY
  rw [lift_prod,lift_prod]
  simp [lift3]

theorem residue_Y (m p q : ℤ) :
    lift3 (R := ZMod 3) (polyY m p q) ≠ (0,0,1) ∧
    lift3 (R := ZMod 3) (polyY m p q) ≠ (0,0,-1) := by
  rw [lift_Y]
  exact obstruction _ _ _

def ev (t : ℝ) (v : Coefs ℝ) := v.1+v.2.1*t+v.2.2*t^2
def conj2 (t : ℝ) (v : Coefs ℝ) :=
  let (a,b,c) := v
  a^2+b^2*(t+t^2)+c^2*(1+t)-a*b*(1+t)+a*c*(1-t^2)-b*c*(1+t+t^2)

theorem ev_mul {t : ℝ} (h : Plastic t) (u v : Coefs ℝ) :
    ev t (prod3 u v) = ev t u * ev t v := by
  rcases u with ⟨a,b,c⟩
  rcases v with ⟨d,e,f⟩
  simp only [ev,prod3]
  linear_combination (-b*f-c*e-c*f*t+c*f)*h.eq

set_option maxHeartbeats 1000000 in
theorem conj_mul {t : ℝ} (h : Plastic t) (u v : Coefs ℝ) :
    conj2 t (prod3 u v) = conj2 t u * conj2 t v := by
  rcases u with ⟨a,b,c⟩
  rcases v with ⟨d,e,f⟩
  simp only [conj2,prod3]
  linear_combination (-a*b*d*f+a*b*e^2-a*b*e*f-a*c*d*e-a*c*d*f*t+a*c*d*f+a*c*e^2*t-
    a*c*e*f*t+a*c*f^2+b^2*d*e+b^2*d*f*t-b^2*e^2*t-b^2*e^2+b^2*e*f*t+b^2*e*f-b^2*f^2-
    b*c*d*e-b*c*d*f*t+b*c*e^2*t+b*c*e^2-b*c*e*f*t-b*c*e*f+b*c*f^2+c^2*d*f-c^2*e^2+c^2*e*f)*h.eq

theorem y_real {t : ℝ} (h : Plastic t) (m p q : ℝ) :
    ev t (polyY m p q) = (m*t+p+q*t^2)^2*(p-q-m*(t-t^2)) := by
  rw [polyY,ev_mul h,ev_mul h]
  simp only [ev]
  ring

theorem y_complex {t : ℝ} (h : Plastic t) (m p q : ℝ) :
    let r := p-q-m*(t-t^2)
    conj2 t (polyY m p q) = (ellipse t (p-m*t) (q-m*t^2))^2*
      (r^2+(3*(t-t^2)+2)*m*r+m^2*(D t*K t)) := by
  intro r
  have A : conj2 t (p,m,q) = ellipse t (p-m*t) (q-m*t^2) := by
    simp only [conj2,ellipse]
    linear_combination -m*(m*t+p*t-p-q)*h.eq
  have B : conj2 t (p-q,-m,m) = r^2+(3*(t-t^2)+2)*m*r+m^2*(D t*K t) := by
    rw [dk h]
    simp only [conj2,r]
    linear_combination 2*m^2*(t-3)*h.eq
  rw [polyY,conj_mul h,conj_mul h,A,B,sq (ellipse ..)]

def reY (t a b c : ℝ) := a-(1+t)*b/2+(1-t^2)*c/2
def imY (t b c : ℝ) := b-(1+t)*c
def jac (t : ℝ) := 3*t^2+2*t
theorem split_conj {t : ℝ} (h : Plastic t) (a b c : ℝ) :
    conj2 t (a,b,c) = reY t a b c ^2 + (t+t^2-(1+t)^2/4)*imY t b c ^2 := by
  simp only [conj2,reY,imY]
  linear_combination -c*(-b+c*t+c)*h.eq

theorem lagrange (t a b c : ℝ) :
    let R := ev t (a,b,c)
    let X := reY t a b c
    let I := imY t b c
    jac t*a = (t^2+t)*R+(2*t^2+t)*X+(t^2+t)/2*I ∧
    jac t*b = (1+t)*R-(1+t)*X+(3*t^2-1)/2*I ∧
    jac t*c = R-X-(3*t+1)/2*I := by
  simp only [ev,reY,imY,jac]
  constructor
  · ring
  constructor <;> ring

theorem interpolation {t : ℝ} (h : Plastic t) (a b c : ℝ)
    (hr : |ev t (a,b,c)| < 0.68) (hz : conj2 t (a,b,c) < 1.34^2) :
    |a| < 2 ∧ |b| < 2 ∧ |c| < 2 := by
  obtain ⟨l,u⟩ := plastic_bounds h
  have hp : 3.2 < jac t := by unfold jac; nlinarith
  have J : 0.55 ≤ t+t^2-(1+t)^2/4 := by nlinarith
  rw [split_conj h] at hz
  have H := mul_le_mul_of_nonneg_right J (sq_nonneg (imY t b c))
  have xx : |reY t a b c| ≤ 1.34 := by
    nlinarith [sq_nonneg (imY t b c),sq_abs (reY t a b c)]
  have ii : |imY t b c| ≤ 1.81 := by
    nlinarith [sq_nonneg (reY t a b c),sq_abs (imY t b c)]
  have bound (x y z w : ℝ) (a0 : 0 ≤ x) (a1 : x ≤ 1.76) (b0 : |y| ≤ 1.9) (c0 : |z| ≤ 0.67)
      (eq : jac t*w = x*ev t (a,b,c)+y*reY t a b c+z*imY t b c) : |w| < 2 := by
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ jac t)
    rw [← abs_of_pos (show 0 < jac t by linarith),← abs_mul,eq,abs_of_pos (show 0 < jac t by linarith)]
    apply lt_of_le_of_lt (abs_add_le ..)
    have H' := abs_add_le (x*ev t (a,b,c)) (y*reY t a b c)
    rw [abs_mul,abs_mul,abs_of_nonneg a0] at H'
    rw [abs_mul]
    linarith only [hp,H',mul_le_mul a1 hr.le (abs_nonneg _) (by norm_num),
      mul_le_mul b0 xx (abs_nonneg _) (by norm_num),mul_le_mul c0 ii (abs_nonneg _) (by norm_num)]
  obtain ⟨A,B,C⟩ := lagrange t a b c
  have ab := bound _ _ _ _ (by nlinarith : 0 ≤ t^2+t) (by nlinarith)
    (by rw [abs_le];constructor <;> nlinarith : |2*t^2+t| ≤ 1.9)
    (by rw [abs_le];constructor <;> nlinarith : |(t^2+t)/2| ≤ 0.67) A
  have bb := bound (1+t) (-(1+t)) ((3*t^2-1)/2) b (by linarith) (by linarith)
    (by rw [abs_le];constructor <;> linarith) (by rw [abs_le];constructor <;> nlinarith)
    (by linarith only [B])
  have cb : |c| < 2 := by
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ jac t)
    rw [← abs_of_pos (show 0 < jac t by linarith),← abs_mul,C,abs_of_pos (show 0 < jac t by linarith)]
    apply lt_of_le_of_lt (abs_sub ..)
    rw [abs_mul]
    have p : |(3*t+1)/2| ≤ 1.64 := by rw [abs_le]; constructor <;> linarith
    linarith only [hp,hr,xx,abs_sub (ev t (a,b,c)) (reY t a b c),
      mul_le_mul p ii (abs_nonneg _) (by norm_num)]
  exact ⟨ab,bb,cb⟩
end GoldenMobius