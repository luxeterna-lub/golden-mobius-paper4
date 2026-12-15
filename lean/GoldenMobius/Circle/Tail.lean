module
public import GoldenMobius.Basic
public import GoldenMobius.Cubic.Norm
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset
def gold := (3 - √5)/2
def beta := (5 - √5)/10
def gamma := (7 + √5)/22
theorem sqrt5sq : (√5:ℝ)^2 = 5 := Real.sq_sqrt (by norm_num)
theorem root_bounds : (2236:ℝ)/1000 < √5 ∧ √5 < 2237/1000 := by
  constructor <;> nlinarith [sqrt5sq,Real.sqrt_nonneg 5]
theorem g_bounds : 19/50 < gold ∧ gold < 2/5 := by
  unfold gold
  constructor <;> linarith [root_bounds.1,root_bounds.2]
theorem g_eq : gold^2 = 3*gold - 1 := by unfold gold; nlinarith [sqrt5sq]

def Guard (y : ℝ) :=
  (∀ q : ℕ, 0 < q → 4/9 ≤ (q+1:ℝ)*near (q*y)) ∨
  (∀ q : ℕ, 0 < q → 19/50 ≤ (q:ℝ)*near (q*y))

theorem flip {y : ℝ} (h : Guard y) : Guard (-y) := by
  simpa only [Guard,mul_neg,near_neg] using h

theorem overlap_step (q r a b : ℝ) (hq : 5 ≤ q) (hl : 5*q ≤ 2*r) (hu : 3*r ≤ 8*q)
    (hd : r*a-q*b = 1) (ha : 0 ≤ a)
    (hs : (4/9 ≤ (q+1)*|a| ∧ 4/9 ≤ (r+1)*|b|) ∨
          (19/50 ≤ q*|a| ∧ 19/50 ≤ r*|b|)) : 0 ≤ b := by
  by_contra! hb
  rw [abs_of_nonneg ha,abs_of_neg hb] at hs
  have hq0 : 0 ≤ q := by linarith
  have hr0 : 0 ≤ r := by linarith
  rcases hs with ⟨c,d⟩|⟨c,d⟩
  · have A := mul_le_mul_of_nonneg_left c (show 0 ≤ r*(r+1) by positivity)
    have B := mul_le_mul_of_nonneg_left d (show 0 ≤ q*(q+1) by positivity)
    have C := congrArg (fun u => u*(q+1)*(r+1)) hd
    linarith only [A,B,C,tail_overlap q r hq hl hu]
  · have A := mul_le_mul_of_nonneg_left c (sq_nonneg r)
    have B := mul_le_mul_of_nonneg_left d (sq_nonneg q)
    have C := congrArg (fun u => u*q*r) hd
    nlinarith only [A,B,C,sq_nonneg (2*r-5*q),mul_le_mul_of_nonneg_left hl hq0,
      show 0 < q^2 by exact pow_pos (by linarith) _]

structure Side (x y : ℝ) (q r : ℕ) (p s : ℤ) : Prop where
  base : 5 ≤ q
  lo : 5*q ≤ 2*r
  hi : 3*r ≤ 8*q
  det : (r:ℝ)*p - q*s = 1
  root : (s:ℝ)-r*x = gold*(p-q*x)
  err : 0 ≤ (p:ℝ)-q*x
  start : 0 ≤ (p:ℝ)-q*y
  gap : |(r:ℝ)-(3-gold)*q| ≤ 2

theorem advance {x y : ℝ} {q r : ℕ} {p s : ℤ} (G : Guard y) (h : Side x y q r p s) :
    Side x y r (3*r-q) s (3*s-p) := by
  obtain ⟨hq,hl,hu,hd,he,ha,hb,hg⟩ := h
  have hr : q ≤ 3*r := by omega
  have gl := g_bounds.1
  have gh := g_bounds.2
  constructor
  · omega
  · omega
  · omega
  · rw [Nat.cast_sub hr]
    push_cast
    linarith
  · rw [Nat.cast_sub hr]
    push_cast
    linear_combination (3-gold)*he - (p-q*x)*g_eq
  · rw [he]
    exact mul_nonneg (by linarith) ha
  · refine overlap_step q r (p-q*y) (s-r*y) (by exact_mod_cast hq)
      (by exact_mod_cast hl) (by exact_mod_cast hu) (by linarith) hb ?_
    rw [abs_sub_comm (p:ℝ),abs_sub_comm (s:ℝ)]
    rcases G with H|H
    · exact Or.inl ⟨(H q (by omega)).trans (mul_le_mul_of_nonneg_left (near_le _ _) (by positivity)),
        (H r (by omega)).trans (mul_le_mul_of_nonneg_left (near_le _ _) (by positivity))⟩
    · exact Or.inr ⟨(H q (by omega)).trans (mul_le_mul_of_nonneg_left (near_le _ _) (by positivity)),
        (H r (by omega)).trans (mul_le_mul_of_nonneg_left (near_le _ _) (by positivity))⟩
  · rw [Nat.cast_sub hr]
    push_cast
    rw [show 3*(r:ℝ)-q-(3-gold)*r = gold*(r-(3-gold)*q) by linear_combination -(q:ℝ)*g_eq,
      abs_mul,abs_of_pos (show 0 < gold by linarith)]
    nlinarith

theorem far_side {x y : ℝ} {q r : ℕ} {p s : ℤ} (G : Guard y) (h : Side x y q r p s)
    (k : ℕ) : ∃ u v : ℕ, ∃ i j : ℤ, k ≤ u ∧ Side x y u v i j := by
  induction k with
  | zero => exact ⟨q,r,p,s,by omega,h⟩
  | succ k ih =>
    obtain ⟨u,v,i,j,hk,H⟩ := ih
    exact ⟨v,_,j,_,by have := H.lo; have := H.base; omega,advance G H⟩

theorem side_bound {x y : ℝ} {q r : ℕ} {p s : ℤ} (h : Side x y q r p s) :
    (p:ℝ)-q*x ≤ 1 ∧ (√5*q-2)*((p:ℝ)-q*x) ≤ 1 := by
  have a : (r-gold*q)*((p:ℝ)-q*x) = 1 := by
    linear_combination h.det + (q:ℝ)*h.root
  have lo : 5*(q:ℝ) ≤ 2*r := by exact_mod_cast h.lo
  have hq : (5:ℝ) ≤ q := by exact_mod_cast h.base
  have B : 1 ≤ (r-gold*q) := by nlinarith [g_bounds.2]
  have C : √5*q-2 ≤ (r-gold*q) := by
    have t := (abs_le.mp h.gap).1
    unfold gold at *
    linarith
  constructor <;> nlinarith only [B,C,h.err,a]

theorem squeeze_side {x y : ℝ} {q r : ℕ} {p s : ℤ} (G : Guard y) (h : Side x y q r p s) :
    y ≤ x := by
  by_contra! bad
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(y-x))
  obtain ⟨u,v,i,j,hk',H⟩ := far_side G h k
  have hu : (k:ℝ) ≤ u := by exact_mod_cast hk'
  have hh := (div_lt_iff₀ (sub_pos.mpr bad)).mp (hk.trans_le hu)
  linarith [H.start,(side_bound H).1]
end GoldenMobius