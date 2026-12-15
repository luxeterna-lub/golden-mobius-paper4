module
public import GoldenMobius.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import GoldenMobius.Cubic.Norm
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset
namespace Film
abbrev V := (ℝ × ℝ) × (ℝ × ℝ)
def polar (u a b : ℝ) := (a*cos u-b*sin u,a*sin u+b*cos u)
def dot2 (x y : ℝ × ℝ) := x.1*y.1+x.2*y.2
def dot (x y : V) := dot2 x.1 y.1+dot2 x.2 y.2
theorem dot_polar (u a b c d : ℝ) :
    dot2 (polar u a b) (polar u c d) = a*c+b*d := by
  simp only [dot2,polar]
  linear_combination (a*c+b*d)*sin_sq_add_cos_sq u

theorem angular {u : ℝ → ℝ} {v x : ℝ} (hu : HasDerivAt u v x) (a b : ℝ) :
    HasDerivAt (fun s => polar (u s) a b) (polar (u x) (-v*b) (v*a)) x := by
  have A := (hu.cos.const_mul a).sub (hu.sin.const_mul b)
  have B := (hu.sin.const_mul a).add (hu.cos.const_mul b)
  convert A.prodMk B using 1
  · rfl
  · ext <;> simp [polar] <;> ring
theorem radial {r : ℝ → ℝ} {v x : ℝ} (hr : HasDerivAt r v x) (u : ℝ) :
    HasDerivAt (fun s => polar u (r s) 0) (polar u v 0) x := by
  simpa [polar] using (hr.mul_const (cos u)).prodMk (hr.mul_const (sin u))

def pos (s u : ℝ) : V := (polar u (cos s) 0,polar (u/2) (sin s) 0)
def ds (s u : ℝ) : V := (polar u (-sin s) 0,polar (u/2) (cos s) 0)
def du (s u : ℝ) : V := (polar u 0 (cos s),polar (u/2) 0 (sin s/2))
def duu (s u : ℝ) : V := (polar u (-cos s) 0,polar (u/2) (-sin s/4) 0)
def speed2 (s : ℝ) := cos s^2+sin s^2/4
def normal (s u : ℝ) : V :=
  (polar u 0 (sin s/2/√(speed2 s)),polar (u/2) 0 (-cos s/√(speed2 s)))

theorem derivatives (s u : ℝ) :
    HasDerivAt (fun x => pos x u) (ds s u) s ∧
    HasDerivAt (fun x => ds x u) (-pos s u) s ∧
    HasDerivAt (pos s) (du s u) u ∧ HasDerivAt (du s) (duu s u) u := by
  have a := hasDerivAt_id' s
  have b := hasDerivAt_id' u
  have c := b.div_const 2
  refine ⟨?_,?_,?_,?_⟩
  · simpa [pos,ds] using (radial a.cos u).prodMk (radial a.sin (u/2))
  · simpa [pos,ds,polar] using (radial a.sin.neg u).prodMk (radial a.cos (u/2))
  · have h := (angular b (cos s) 0).prodMk (angular c (sin s) 0)
    convert h using 1
    · rfl
    · ext <;> simp only [du,polar] <;> ring
  · have h := (angular b 0 (cos s)).prodMk (angular c 0 (sin s/2))
    convert h using 1
    · rfl
    · ext <;> simp [duu,polar] <;> ring

theorem speed_pos (s : ℝ) : 0 < speed2 s := by
  unfold speed2
  nlinarith [sin_sq_add_cos_sq s,sq_nonneg (cos s)]

theorem first_form (s u : ℝ) :
    dot (pos s u) (pos s u) = 1 ∧ dot (ds s u) (ds s u) = 1 ∧
    dot (ds s u) (du s u) = 0 ∧ dot (du s u) (du s u) = speed2 s := by
  simp only [dot,pos,ds,du,speed2,dot_polar]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [sin_sq_add_cos_sq s]

theorem is_normal (s u : ℝ) :
    dot (normal s u) (pos s u) = 0 ∧ dot (normal s u) (ds s u) = 0 ∧
    dot (normal s u) (du s u) = 0 ∧ dot (normal s u) (normal s u) = 1 := by
  have hp := speed_pos s
  have ht : 0 < √(speed2 s) := by positivity
  simp only [dot,pos,ds,du,normal,dot_polar]
  refine ⟨by ring,by ring,by ring,?_⟩
  field_simp
  have h := sq_sqrt hp.le
  unfold speed2 at *
  linarith

def mean (s u : ℝ) :=
  (-dot (pos s u) (normal s u)/dot (ds s u) (ds s u) +
    dot (duu s u) (normal s u)/dot (du s u) (du s u))/2
theorem minimal (s u : ℝ) : mean s u = 0 := by
  simp [mean,dot,pos,duu,normal,dot_polar]

theorem twist (s u : ℝ) :
    pos (-s) (u+2*π) = pos s u ∧ normal (-s) (u+2*π) = -normal s u ∧
    normal s (u+4*π) = normal s u := by
  simp [normal,pos,speed2,polar,show (u+2*π)/2 = u/2+π by ring,
    show (u+2*π+2*π)/2 = u/2+2*π by ring,show u+4*π = u+2*π+2*π by ring,
    sin_add_pi,cos_add_pi,sin_add_two_pi,cos_add_two_pi]
  constructor <;> ring

def curvature (s u : ℝ) := |dot (duu s u) (ds s u)/dot (du s u) (du s u)|
theorem boundary (s u : ℝ) (l : 0 < s) (r : s < π/2) :
    curvature s u = 3*sin s*cos s/(4*cos s^2+sin s^2) := by
  have a := sin_pos_of_pos_of_lt_pi l (by linarith [pi_pos])
  have b := cos_pos_of_mem_Ioo (show s ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],r⟩)
  rw [curvature,(first_form s u).2.2.2]
  simp only [dot,duu,ds,dot_polar]
  rw [show -cos s * -sin s+0*0+(-sin s/4*cos s+0*0) = 3*sin s*cos s/4 by ring,
    abs_of_nonneg (div_nonneg (by positivity) (speed_pos s).le)]
  unfold speed2
  field_simp

theorem at_clifford (u : ℝ) : curvature (π/4) u = 3/5 := by
  rw [boundary _ _ (by positivity) (by linarith [pi_pos]),sin_pi_div_four,cos_pi_div_four]
  exact film_boundary _ (by positivity)

def willmore (s : ℝ) := π^2/(sin s*cos s)
theorem clifford (s : ℝ) (l : 0 < s) (r : s < π/2) :
    2*π^2 ≤ willmore s ∧ (willmore s = 2*π^2 ↔ s = π/4) := by
  have a := sin_pos_of_pos_of_lt_pi l (by linarith [pi_pos])
  have b := cos_pos_of_mem_Ioo (show s ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],r⟩)
  rw [willmore,le_div_iff₀ (mul_pos a b),div_eq_iff (mul_pos a b).ne']
  have H := sin_sq_add_cos_sq s
  have P : 0 < π^2 := by positivity
  constructor
  · linarith [mul_le_mul_of_nonneg_left (show 2*sin s*cos s ≤ 1 by nlinarith [sq_nonneg (sin s-cos s)]) P.le]
  constructor
  · intro e
    have eq : 1 = 2*sin s*cos s := mul_left_cancel₀ P.ne' (by linarith)
    have same : sin s = sin (π/2-s) := by rw [sin_pi_div_two_sub];nlinarith [sq_nonneg (sin s-cos s)]
    have id := strictMonoOn_sin.injOn (show s ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,r.le⟩)
      (show π/2-s ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩) same
    linarith
  rintro rfl
  rw [sin_pi_div_four,cos_pi_div_four]
  linear_combination -(π^2/2)* (sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

theorem torus_line (x y a b s u : ℝ) :
    let X := x+a*u
    let Y := y+b*u
    let acc : V := (polar X (-a^2*cos s) 0,polar Y (-b^2*sin s) 0)
    HasDerivAt (fun v => (polar (x+a*v) (cos s) 0,polar (y+b*v) (sin s) 0))
      (polar X 0 (a*cos s),polar Y 0 (b*sin s)) u ∧
    HasDerivAt (fun v => (polar (x+a*v) 0 (a*cos s),polar (y+b*v) 0 (b*sin s))) acc u ∧
    dot acc (polar X 0 (cos s),(0,0)) = 0 ∧ dot acc ((0,0),polar Y 0 (sin s)) = 0 := by
  intro X Y acc
  have A := ((hasDerivAt_id' u).const_mul a).const_add x
  have B := ((hasDerivAt_id' u).const_mul b).const_add y
  refine ⟨?_,?_,?_,?_⟩
  · simpa [X,Y] using (angular A (cos s) 0).prodMk (angular B (sin s) 0)
  · convert (angular A 0 (a*cos s)).prodMk (angular B 0 (b*sin s)) using 1
    · ext <;> simp only [acc,X,Y,polar] <;> ring
  · simp [dot,acc,dot2,polar];ring
  · simp [dot,acc,dot2,polar];ring
end Film
end GoldenMobius