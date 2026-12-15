module
public import GoldenMobius.Cubic.Strict
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Order.LiminfLimsup
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Filter Topology

structure UnitOrbit (t : ℝ) (z : ℂ) (u : Circle) : Prop where
  poly : z^3+z^2-1=0
  relation : z+t+(t:ℂ)^2*z^2=0
  unit : z*((√t:ℝ):ℂ)*u=1
  im : (z^2).im ≠ 0
  size : ‖1+z^2‖^2 = K t

theorem orbit_exists {t : ℝ} (h : Plastic t) : ∃ z u, UnitOrbit t z u := by
  obtain ⟨l,r⟩ := plastic_bounds h
  let a := -(1+t)/2
  let b := √(t+t^2-a^2)
  let z : ℂ := ⟨a,b⟩
  have hp : 0 < t+t^2-a^2 := by unfold a; nlinarith
  have hb : b^2 = t+t^2-a^2 := sq_sqrt hp.le
  have bp : 0 < b := sqrt_pos.mpr hp
  have he : z^2+(1+(t:ℂ))*z+(t+t^2:ℂ) = 0 := by
    apply Complex.ext <;> simp [sq,z] <;> unfold a at * <;> linarith
  have H : (t:ℂ)^3+(t:ℂ)^2-1=0 := by exact_mod_cast h.eq
  have hn : ‖z*((√t:ℝ):ℂ)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm_mul,mul_pow,Complex.sq_norm,Complex.normSq_apply,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,sq_sqrt h.lo]
    change (a*a+b*b)*t = 1^2
    linarith [congrArg (fun w => w*t) hb,h.eq]
  let w : Circle := ⟨z*((√t:ℝ):ℂ), mem_sphere_zero_iff_norm.2 hn⟩
  refine ⟨z,w⁻¹,?_,?_,?_,?_,?_⟩
  · linear_combination (z-t)*he + H
  · linear_combination (t:ℂ)^2*he - (z+t)*H
  · change (w:ℂ)*↑(w⁻¹) = 1
    rw [← Circle.coe_mul,mul_inv_cancel,Circle.coe_one]
  · rw [sq,Complex.mul_im]
    change a*b+b*a ≠ 0
    have ha : a < 0 := by unfold a; linarith
    nlinarith [mul_neg_of_neg_of_pos ha bp]
  · have hn' : ‖z‖^2 = t+t^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change a*a+b*b = _
      linarith
    have hz : (z^2).re = a*a-b*b := by rw [sq,Complex.mul_re]
    have hs : ‖1+z^2‖^2 = 1+2*(z^2).re+‖z^2‖^2 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.one_re,Complex.one_im];ring
    rw [hs,norm_pow,hn',hz]
    unfold K a at *
    linear_combination -2*hb + (t+1)*h.eq

structure Triple where
  m : ℕ
  p : ℕ
  q : ℕ
def vec : ℕ → Triple
  | 0 => ⟨0,1,0⟩
  | n+1 => let v := vec n; ⟨v.p+v.q,v.m,v.p⟩

theorem vec_pos (n : ℕ) : 0 < (vec n).p+(vec n).q ∧ 0 < (vec n).m+(vec n).p := by
  induction n with
  | zero => decide
  | succ n ih => simp only [vec];omega

theorem eigen {R : Type} [Field R] (z : R) (h : z^3+z^2-1=0) (n : ℕ) :
    z*(vec n).m+(vec n).p+z^2*(vec n).q = (z⁻¹)^n := by
  have hz : z ≠ 0 := by intro e; simp [e] at h
  induction n with
  | zero => simp [vec]
  | succ n ih =>
    rw [pow_succ (z⁻¹),← ih,vec]
    push_cast
    apply mul_left_cancel₀ hz
    rw [mul_left_comm z (_+_) (z⁻¹), mul_inv_cancel₀ hz]
    linear_combination ((vec n).p:R)*h

def ep (t : ℝ) (n : ℕ) := (vec n).p-(vec n).m*t
def fp (t : ℝ) (n : ℕ) := (vec n).q-(vec n).m*t^2
theorem real_coord {t : ℝ} (h : Plastic t) (n : ℕ) :
    (vec n).m*D t + ep t n + t^2*fp t n = (t⁻¹)^n := by
  unfold D ep fp
  linear_combination eigen _ h.eq n

theorem cpx_coord {t : ℝ} {z : ℂ} {u : Circle} (o : UnitOrbit t z u) (n : ℕ) :
    (ep t n:ℂ)+(fp t n:ℂ)*z^2 = ((√t:ℝ):ℂ)^n*(u:ℂ)^n := by
  have e : z⁻¹ = ((√t:ℝ):ℂ)*u := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_assoc,o.unit]
  rw [← mul_pow,← e,← eigen _ o.poly]
  unfold ep fp
  push_cast
  linear_combination -((vec n).m:ℂ)*o.relation

theorem nonreal {t : ℝ} (h : Plastic t) {z : ℂ} {u : Circle} (o : UnitOrbit t z u)
    (n : ℕ) (hn : 0 < n) : u^n ≠ 1 := by
  intro bad
  have hc := cpx_coord o n
  rw [← Circle.coe_pow,bad,Circle.coe_one,mul_one,← Complex.ofReal_pow] at hc
  have hi := congrArg Complex.im hc
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    zero_add,zero_mul,add_zero] at hi
  have hf := (mul_eq_zero.mp hi).resolve_right o.im
  let m := (vec n).m
  let q := (vec n).q
  have hm : 0 < m := by
    cases n with
    | zero => omega
    | succ n => exact (vec_pos n).1
  have hq : (q:ℝ) = m*t^2 := sub_eq_zero.mp hf
  have tp : 0 < t := by linarith [(plastic_bounds h).1]
  have qp : 0 < q := by exact_mod_cast (show (0:ℝ) < q by rw [hq]; positivity)
  have A := strict_product h (m*q) (Nat.mul_pos hm qp)
  have B : near ((↑(m*q:ℕ):ℝ)*t) ≤ 0 := by
    refine (near_le _ ((m:ℤ)*(m-q))).trans ?_
    push_cast
    rw [hq,show (m:ℝ)*(m*t^2)*t-m*(m-m*t^2) = 0 by linear_combination (m:ℝ)^2*h.eq,abs_zero]
  have C : near ((↑(m*q:ℕ):ℝ)*t^2) ≤ 0 := by
    refine (near_le _ ((q:ℤ)^2)).trans ?_
    push_cast
    rw [hq]
    ring_nf
    simp
  have E : err t (t^2) (m*q) = 0 := le_antisymm (max_le B C) ((near_nn _).trans (le_max_left _ _))
  norm_num [E] at A

theorem directions {u : Circle} (h : ∀ n : ℕ, 0 < n → u^n ≠ 1) (w : Circle) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto (fun i => (u:ℂ)^(k i)) atTop (𝓝 (w:ℂ)) := by
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)
  obtain ⟨a,rfl⟩ := e.surjective u
  have ho : addOrderOf a = 0 := by
    by_contra H
    apply h _ (Nat.pos_of_ne_zero H)
    simp [e,AddCircle.homeomorphCircle_apply,← AddCircle.toCircle_nsmul,addOrderOf_nsmul_eq_zero]
  have hd := denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_iff.mpr ho)
  have hd' : DenseRange (fun n : ℕ => e a ^ n) := by
    simpa only [Function.comp_def,e,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_nsmul]
      using e.surjective.denseRange.comp hd e.continuous
  have H (i : ℕ) : ∃ j : ℕ, i ≤ j ∧ dist (e a ^ j) w < 1/((i:ℝ)+1) := by
    let g := Homeomorph.mulLeft (e a ^ i)
    obtain ⟨j,hj⟩ := (g.surjective.denseRange.comp hd' g.continuous).exists_dist_lt w
      (by positivity : (0:ℝ) < 1/((i:ℝ)+1))
    exact ⟨i+j,by omega,by rw [dist_comm,pow_add];exact hj⟩
  choose k hk he using H
  refine ⟨k,tendsto_atTop_mono hk tendsto_id,?_⟩
  have Ht : Tendsto (fun i => e a ^ k i) atTop (𝓝 w) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).mono
      fun i hi => (he i).trans hi
  simp_rw [← Circle.coe_pow]
  exact (continuous_subtype_val.tendsto w).comp Ht
end GoldenMobius