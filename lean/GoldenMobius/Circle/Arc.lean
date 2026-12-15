module
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import GoldenMobius.Circle.Chord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset

def fourth := (9+√5)/38
def lag := 1-3*fourth
def Cstar := 1/√5
def arc (s d : ℝ) := d*sinc (π*s*d)
def As (s x : ℝ) := infPos (fun q => (q+1:ℝ)*arc s (near (q*x)))
def path (s : ℝ) := 4*arc s lag

theorem arc_zero (d : ℝ) : arc 0 d = d := by simp [arc]
theorem arc_sin {s : ℝ} (h : 0 < s) (d : ℝ) : arc s d = sin (π*s*d)/(π*s) := by
  by_cases hd : d = 0
  · simp [hd,arc]
  rw [arc,sinc_of_ne_zero (by positivity)]
  field_simp

theorem sinc_dec {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ π) (h : x < y) :
    sinc y < sinc x := by
  have hp := hx.trans_lt h
  rw [sinc_of_ne_zero hp.ne']
  rcases hx.eq_or_lt with rfl|hx
  · rw [sinc_zero,div_lt_iff₀ hp,one_mul]
    exact sin_lt hp
  have a : 0 < x/y := div_pos hx hp
  have b : 0 < 1-x/y := sub_pos.mpr ((div_lt_one hp).mpr h)
  have H := strictConcaveOn_sin_Icc.2 ⟨le_refl 0,pi_pos.le⟩ ⟨hp.le,hy⟩ hp.ne b a
    (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,sin_zero,div_mul_cancel₀ _ hp.ne'] at H
  rw [sinc_of_ne_zero hx.ne',div_lt_div_iff₀ hp hx]
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp] at H
  linarith

theorem arc_dec {d s v : ℝ} (hd : 0 < d) (hu : d ≤ 1/2) (hs : 0 ≤ s)
    (hv : v ≤ 1) (h : s < v) : arc v d < arc s d := by
  have hh : v*d ≤ 1 := by nlinarith
  exact mul_lt_mul_of_pos_left (sinc_dec (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left hh pi_pos.le])
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h pi_pos) hd)) hd

theorem arc_le {s d : ℝ} (h : 0 ≤ d) : arc s d ≤ d := by
  exact mul_le_of_le_one_right h (sinc_le_one _)
theorem arc_inc {s a b : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (ha : 0 ≤ a)
    (hb : b ≤ 1/2) (h : a ≤ b) : arc s a ≤ arc s b := by
  rcases hs.eq_or_lt with rfl|hp
  · simpa only [arc_zero] using h
  rw [arc_sin hp,arc_sin hp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sin_le_sin_of_le_of_le_pi_div_two
  · linarith [show 0 ≤ π*s*a by positivity,pi_pos]
  · have y : s*b ≤ 1/2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left y pi_pos.le]
  gcongr

theorem arc_nn {s d : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (hd : 0 ≤ d) (he : d ≤ 1/2) :
    0 ≤ arc s d := by
  have hz : arc s 0 = 0 := by simp [arc]
  exact hz ▸ arc_inc hs hu le_rfl he hd

theorem score_spec {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (x a : ℝ) :
    a ≤ As s x ↔ ∀ q : ℕ, 0 < q → a ≤ (q+1:ℝ)*arc s (near (q*near x)) := by
  simp only [reduced]
  exact infPos_spec (fun q _ => mul_nonneg (by positivity) (arc_nn hs hu (near_nn _) (near_half _))) a

theorem arc_shift {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (x : ℝ) :
    As s x = infPos (fun q => (q+1:ℝ)*arc s (delta (q+1) x)) := by
  have nn (q : ℕ) (hq : 0 < q) : 0 ≤ (q+1:ℝ)*arc s (delta (q+1) x) := by
    obtain ⟨i,_,he⟩ := (least_spec (show 2 ≤ q+1 by omega) (fun k => near (k*x))).1
    rw [delta,he]
    exact mul_nonneg (by positivity) (arc_nn hs hu (near_nn _) (near_half _))
  apply le_antisymm
  · apply (infPos_spec nn _).mpr
    intro q hq
    obtain ⟨i,hi,he⟩ := (least_spec (show 2 ≤ q+1 by omega) (fun k => near (k*x))).1
    have hh := (score_spec hs hu x _).mp le_rfl i hi.1
    rw [reduced] at hh
    rw [delta,he]
    exact hh.trans (mul_le_mul_of_nonneg_right (by gcongr; omega) (arc_nn hs hu (near_nn _) (near_half _)))
  · apply (score_spec hs hu x _).mpr
    intro q hq
    rw [reduced]
    obtain ⟨⟨i,_,he⟩,hl⟩ := least_spec (show 2 ≤ q+1 by omega) (fun k => near (k*x))
    refine ((infPos_spec nn _).mp le_rfl q hq).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact arc_inc hs hu (by rw [delta,he];exact near_nn _) (near_half _) (hl q hq (by omega))

theorem lag_bound : 0.112942001776332392 < lag ∧ lag < 0.112942001776332393 := by
  unfold lag fourth
  constructor <;> nlinarith [sqrt5sq,Real.sqrt_nonneg 5]
theorem path_cont : Continuous path := by
  unfold path arc
  exact continuous_const.mul (continuous_const.mul (continuous_sinc.comp (by fun_prop)))
theorem path_strict {x y : ℝ} (a : 0 ≤ x) (b : y ≤ 1) (h : x < y) : path y < path x :=
  mul_lt_mul_of_pos_left (arc_dec (by linarith [lag_bound.1]) (by linarith [lag_bound.2]) a b h)
    (by norm_num)
end GoldenMobius