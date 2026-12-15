module
public import GoldenMobius.Cubic.Limit
public import GoldenMobius.Cubic.Dual
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset
open Filter Topology

theorem argument_irrational {t : ℝ} (h : Plastic t) {z : ℂ} {u : Circle}
    (o : UnitOrbit t z u) : Irrational (z.arg/π) := by
  have hp : 0 < t := by linarith [(plastic_bounds h).1]
  let a : AddCircle (2*π) := z.arg
  have hz : z*((√t:ℝ):ℂ) = ↑(u⁻¹) := by
    apply mul_right_cancel₀ (show (u:ℂ) ≠ 0 from by exact_mod_cast Circle.coe_ne_zero u)
    rw [o.unit,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one]
  have he : a.toCircle = u⁻¹ := by
    unfold a
    rw [AddCircle.toCircle_apply_mk,div_self (by positivity : 2*π ≠ 0),one_mul,
      ← Complex.arg_mul_real (by positivity : 0 < √t),hz,Circle.exp_arg]
  have ho : addOrderOf a = 0 := by
    by_contra bad
    apply nonreal h o _ (Nat.pos_of_ne_zero bad)
    have e := congrArg AddCircle.toCircle (addOrderOf_nsmul_eq_zero a)
    rw [AddCircle.toCircle_nsmul,he,inv_pow,AddCircle.toCircle_zero,inv_eq_one] at e
    exact e
  let _ : Fact (0 < 2*π) := ⟨by positivity⟩
  have H : Irrational (z.arg/(2*π)) :=
    AddCircle.denseRange_zsmul_coe_iff.mp (AddCircle.denseRange_zsmul_iff.mpr ho)
  convert H.natCast_mul (show (2:ℕ) ≠ 0 by decide) using 1
  push_cast
  ring

def score2 (x y : ℝ) (n : ℕ) := (n:ℝ)*(err x y n)^2
def sharp2 (t : ℝ) := 1/(8*t^2+7*t-4)
theorem square_score (x y : ℝ) (n : ℕ) : (scaled x y n)^2 = score2 x y n := by
  rw [scaled,score2,mul_pow,sq_sqrt (by positivity)]

theorem strict2 {t : ℝ} (h : Plastic t) (n : ℕ) (hn : 0 < n) :
    sharp2 t < score2 t (t^2) n := by
  have hp : 0 < D t*K t := by linarith [(constants h).2.2.2.2]
  rw [sharp2,← dk h,div_lt_iff₀ hp,score2]
  linarith only [by_square h n hn]

theorem plastic_constant {t : ℝ} (h : Plastic t) :
    (∀ n, 0 < n → sharp2 t < score2 t (t^2) n) ∧
    infPos (score2 t (t^2)) = sharp2 t ∧ liminf (score2 t (t^2)) atTop = sharp2 t := by
  obtain ⟨m,a,hm,ha,hb⟩ := approximate h
  have C : (best t)^2 = sharp2 t := by
    rw [best,sharp2,← dk h,div_pow,one_pow,sq_sqrt (by linarith [(constants h).2.2.2.2])]
  have upper (c : ℝ) (hc : ∀ᶠ n in atTop, c ≤ score2 t (t^2) n) : c ≤ sharp2 t := by
    rw [← C]
    apply ge_of_tendsto (ha.pow 2)
    filter_upwards [hm.eventually hc] with i hi
    rw [← square_score] at hi
    exact hi.trans (pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _)
      ((near_nn _).trans (le_max_left _ _))) (hb i) 2)
  have hl : ∀ᶠ n in atTop, sharp2 t ≤ score2 t (t^2) n :=
    (eventually_ge_atTop 1).mono fun n hn => (strict2 h n hn).le
  have hz : ∀ n, 0 < n → 0 ≤ score2 t (t^2) n := fun n _ => by rw [← square_score]; positivity
  have hco : IsCoboundedUnder (· ≥ ·) atTop (score2 t (t^2)) := ⟨sharp2 t,fun c hc => upper c hc⟩
  refine ⟨strict2 h,?_,?_⟩
  · exact le_antisymm (upper _ ((eventually_ge_atTop 1).mono
      fun n hn => (infPos_spec hz _).mp le_rfl n hn))
      ((infPos_spec hz _).mpr fun n hn => (strict2 h n hn).le)
  exact le_antisymm (liminf_le_of_le (isBoundedUnder_of_eventually_ge hl) upper)
    (le_liminf_of_le hco hl)

theorem change_of_basis {t : ℝ} (h : Plastic t) :
    let ρ := t⁻¹
    ρ^2 = 1+t ∧ ρ^2-ρ = 1-t^2 ∧
    score2 (ρ^2) (ρ^2-ρ) = score2 t (t^2) := by
  intro ρ
  have hp : 0 < t := by linarith [(plastic_bounds h).1]
  have A : ρ^2 = 1+t := by
    unfold ρ
    field_simp
    linarith [h.eq]
  have B : ρ^2-ρ = 1-t^2 := by
    rw [A]
    unfold ρ
    field_simp
    linarith [h.eq]
  refine ⟨A,B,?_⟩
  funext n
  rw [B,A,score2,score2,err,err,reflected,
    show (n:ℝ)*(1+t) = n*t- (↑(-(n:ℤ)):ℝ) by push_cast;ring,near_sub]

def transform : Coefs ℤ ≃ Coefs ℤ where
  toFun v := (v.1+v.2.1+v.2.2,v.2.1,-v.2.2)
  invFun v := (v.1-v.2.1+v.2.2,v.2.1,-v.2.2)
  left_inv := by rintro ⟨a,b,c⟩;simp;ring
  right_inv := by rintro ⟨a,b,c⟩;simp;ring

theorem integral_transform {t : ℝ} (h : Plastic t) (a b c : ℤ) :
    a+b*(t⁻¹)^2+c*((t⁻¹)^2-t⁻¹) = ev t (lift3 (transform (a,b,c))) := by
  obtain ⟨A,B,_⟩ := change_of_basis h
  rw [B,A]
  simp [transform,lift3,ev]
  ring

def paperVec : ℕ → Triple
  | 0 => ⟨1,0,0⟩
  | n+1 => vec n
theorem inverse_step (n : ℕ) :
    let u := paperVec n
    let v := paperVec (n+1)
    (v.m,v.p,v.q) = (u.p+u.q,u.m,u.p) := by cases n <;> rfl

theorem paper_eigen {R : Type} [Field R] (z : R) (h : z^3+z^2-1=0) (n : ℕ) :
    z*(paperVec (n+1)).m+(paperVec (n+1)).p+z^2*(paperVec (n+1)).q = (z⁻¹)^n :=
  eigen z h n

-- The class and its asymptotic upper bound are external parameters.
theorem cusick_corollary {t : ℝ} (h : Plastic t) (S : Set (ℝ × ℝ))
    (mem : ((t⁻¹)^2,(t⁻¹)^2-t⁻¹) ∈ S)
    (cusick : ∀ p ∈ S, ∀ b : ℝ, (∀ᶠ n in atTop, b ≤ score2 p.1 p.2 n) → b ≤ sharp2 t) :
    IsGreatest ((fun p : ℝ × ℝ => infPos (score2 p.1 p.2)) '' S) (sharp2 t) := by
  constructor
  · refine ⟨_,mem,?_⟩
    change infPos (score2 ((t⁻¹)^2) ((t⁻¹)^2-t⁻¹)) = sharp2 t
    rw [(change_of_basis h).2.2,(plastic_constant h).2.1]
  rintro _ ⟨p,hp,rfl⟩
  apply cusick p hp
  have hz : ∀ n, 0 < n → 0 ≤ score2 p.1 p.2 n := fun n _ => by rw [← square_score]; positivity
  exact (eventually_ge_atTop 1).mono fun n hn => (infPos_spec hz _).mp le_rfl n hn
end GoldenMobius