module
public import GoldenMobius.Circle.Prasad
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset
def peak := 2*π/√5
theorem sin_minor {d : ℝ} (hd : 0 ≤ d) :
    2*π*(d-2*d^3) ≤ chord d := by
  have h : π^2 ≤ 12 := by nlinarith [pi_lt_d2,pi_pos]
  have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ π*d^3 by positivity)
  unfold chord
  linarith [sin_ge_sub_cube (show 0 ≤ π*d by positivity)]

theorem certified {q d t : ℝ} (hq : 0 ≤ q) (hd : d ≤ 1/2)
    (ht : 0 ≤ t) (le : t ≤ d) (h : 1 < (q+1)*(t-2*t^3)*√5) :
    peak < (q+1)*chord d := by
  have l := mul_le_mul_of_nonneg_left ((sin_minor ht).trans (chord_mono ht hd le))
    (show 0 ≤ q+1 by positivity)
  refine lt_of_lt_of_le ?_ l
  rw [peak,div_lt_iff₀ (by positivity : 0 < √5)]
  linarith [mul_lt_mul_of_pos_left h pi_pos]

theorem large_chord (q d : ℝ) (hq : 4 ≤ q) (hd : 0 ≤ d) (hu : d ≤ 1/2)
    (H : 1 ≤ √5*q*d+11*d^2) : peak < (q+1)*chord d := by
  have hp : 0 < q := by linarith
  let t := 1/(√5*(q+1/2))
  have ht : 0 < t := by unfold t; positivity
  have he : √5*(q+1/2)*t = 1 := by unfold t; field_simp
  have hs : 22*t < √5 := by
    have a : 22 < √5*(√5*(q+1/2)) := by
      rw [← mul_assoc,← sq,sqrt5sq]; linarith
    have b := mul_lt_mul_of_pos_right a ht
    linarith [congrArg (fun z => √5*z) he]
  have htd : t ≤ d := by
    by_contra! bad
    have h1 := mul_lt_mul_of_pos_left bad (show 0 < √5*q by positivity)
    nlinarith [mul_lt_mul_of_pos_right hs ht]
  apply certified hp.le hu ht.le htd
  have h2 : 5*(q+1/2)^2*t^2 = 1 := by
    rw [← sqrt5sq, ← mul_pow, ← mul_pow, he, one_pow]
  have h3 : 4*(q+1)*t^2 < 1 := by
    nlinarith only [h2,mul_lt_mul_of_pos_right (show 4*(q+1) < 5*(q+1/2)^2 by nlinarith)
      (sq_pos_of_pos ht)]
  linarith only [he,mul_lt_mul_of_pos_right h3 (show 0 < √5*t by positivity)]

theorem small_near (x t : ℝ) (p : ℤ) (h : (p:ℝ)+t ≤ x) (h' : x ≤ p+1-t) :
    t ≤ near x := by
  rcases le_or_gt (round x) p with le|lt
  · have a : (round x:ℝ) ≤ p := by exact_mod_cast le
    exact le_trans (by linarith : t ≤ x-round x) (le_abs_self _)
  have a : (p:ℝ)+1 ≤ round x := by exact_mod_cast (show p+1 ≤ round x by omega)
  exact le_trans (by linarith : t ≤ -(x-round x)) (neg_le_abs _)

set_option maxHeartbeats 800000 in
theorem all_chord {x : ℝ} (h : x = gold ∨ x = beta ∨ x = gamma) (q : ℕ) (hq : 0 < q) :
    peak < (q+1:ℝ)*chord (near (q*x)) := by
  by_cases hb : 4 ≤ q
  · exact large_chord q _ (by exact_mod_cast hb) (near_nn _) (near_half _) (forms h q hq)
  have l := root_bounds.1
  have u := root_bounds.2
  interval_cases q
  · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 27/100 by norm_num)
    · rcases h with rfl|rfl|rfl
      · apply small_near _ _ 0 <;> unfold gold <;> norm_num <;> linarith
      · apply small_near _ _ 0 <;> unfold beta <;> norm_num <;> linarith
      · apply small_near _ _ 0 <;> unfold gamma <;> norm_num <;> linarith
    · norm_num; linarith
  · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 16/100 by norm_num)
    · rcases h with rfl|rfl|rfl
      · apply small_near _ _ 0 <;> unfold gold <;> norm_num <;> linarith
      · apply small_near _ _ 0 <;> unfold beta <;> norm_num <;> linarith
      · apply small_near _ _ 0 <;> unfold gamma <;> norm_num <;> linarith
    · norm_num; linarith
  · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 14/100 by norm_num)
    · rcases h with rfl|rfl|rfl
      · apply small_near _ _ 1 <;> unfold gold <;> norm_num <;> linarith
      · apply small_near _ _ 0 <;> unfold beta <;> norm_num <;> linarith
      · apply small_near _ _ 1 <;> unfold gamma <;> norm_num <;> linarith
    · norm_num; linarith

theorem sin_cut {u : ℝ} (hp : 0 ≤ u) (hu : u ≤ 1/2) :
    sin u ≤ u-u^3/7 := by
  let z := u/3
  have hz : 0 ≤ z := by unfold z; positivity
  have hh : z ≤ 1/6 := by unfold z; linarith
  have hh' : z^2 ≤ 1/36 := by nlinarith
  have hl : 99/100*z ≤ sin z := by
    linarith [sin_ge_sub_cube hz,mul_le_mul_of_nonneg_right hh' hz]
  have hc := pow_le_pow_left₀ (by positivity) hl 3
  have he : sin u = 3*sin z-4*sin z^3 := by rw [← sin_three_mul,show 3*z=u by unfold z; ring]
  rw [he,show u=3*z by unfold z; ring]
  linarith only [hc,sin_le hz,pow_nonneg hz 3]

theorem eliminated (x : ℝ) (l : 407/1377 ≤ x) (u : x ≤ 293/990) :
    4*chord (near (3*x)) < peak := by
  let d : ℝ := 227/2000
  have h : near (3*x) ≤ d := by
    refine (near_le _ 1).trans ?_
    rw [Int.cast_one,abs_le]; unfold d; constructor <;> linarith
  have hm := chord_mono (near_nn _) (show d ≤ 1/2 by unfold d; norm_num) h
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)) ?_
  unfold chord d peak
  rw [lt_div_iff₀ (by positivity : 0 < √5)]
  have hc := sin_cut (show 0 ≤ π*(227/2000) by positivity) (by linarith [pi_lt_d2])
  have hp : 9 < π^2 := by nlinarith [pi_gt_three]
  have ht : sin (π*(227/2000)) ≤ π*(227/2000-9*(227/2000)^3/7) := by
    linarith [mul_lt_mul_of_pos_left hp pi_pos]
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ √5 by positivity),
    mul_lt_mul_of_pos_left root_bounds.2 pi_pos,pi_pos]
end GoldenMobius