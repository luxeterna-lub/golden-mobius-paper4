module
public import GoldenMobius.Circle.Arc
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset

def form (A B p q : ℤ) := A*p^2+B*p*q+q^2
def Seeds (A B p q u v : ℤ) :=
    |p*v-q*u|=1 ∧ |form A B p q|=1 ∧ form A B p q = -form A B u v ∧
    form A B (p+u) (q+v) = form A B p q
theorem initial : Seeds 1 (-3) 2 5 3 8 ∧ Seeds 5 (-5) 2 7 3 11 ∧
    Seeds 11 (-7) 5 12 8 19 ∧ Seeds 19 (-9) 5 17 8 27 := by unfold Seeds; decide
theorem propagate {A B p q u v : ℤ} (h : Seeds A B p q u v) :
    Seeds A B u v (p+u) (q+v) := by
  obtain ⟨d,a,b,c⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · rw [show u*(q+v)-v*(p+u) = -(p*v-q*u) by ring,abs_neg,d]
  · rwa [b,abs_neg] at a
  · linarith
  unfold form at *
  linarith

theorem fourth_sides (y : ℝ) (hl : 5/17 ≤ y) (hr : y ≤ 8/27) :
    Side fourth y 27 71 8 21 ∧ Side (-fourth) (-y) 17 44 (-5) (-13) := by
  constructor <;> constructor <;> norm_num [fourth,gold,abs_le] <;>
    first | constructor <;> linarith [lag_bound.1,lag_bound.2,root_bounds.1,root_bounds.2,sqrt5sq] |
            linarith [root_bounds.1,root_bounds.2,sqrt5sq]

theorem uniform_forms {x : ℝ} (h : (x = gold ∨ x = beta ∨ x = gamma) ∨ x = fourth)
    (q : ℕ) (hq : 0 < q) : 1 ≤ √5*q*near (q*x)+19*near (q*x)^2 := by
  rcases h with H|rfl
  · linarith [forms H q hq,sq_nonneg (near (q*x))]
  have H := form_lower fourth 19 (-9) q hq (by decide) (by decide)
    (by unfold fourth; norm_num; linarith [sqrt5sq])
    (by unfold fourth; norm_num; rw [abs_of_pos] <;> linarith [root_bounds.1])
  norm_num at H
  exact H

theorem uniform_large (q d : ℝ) (hq : 8 ≤ q) (hd : 0 ≤ d) (hu : d ≤ 1/2)
    (H : 1 ≤ √5*q*d+19*d^2) : peak < (q+1)*chord d := by
  have hp : 0 < q := by linarith
  let t := 1/(√5*(q+1/2))
  have ht : 0 < t := by unfold t; positivity
  have he : √5*(q+1/2)*t = 1 := by unfold t; field_simp
  have hs : 38*t < √5 := by
    have a : 38 < √5*(√5*(q+1/2)) := by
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

theorem exceptional : near (3*fourth) = lag := by
  have h : round (3*fourth) = 1 := by
    rw [round_eq_iff,Set.mem_Ico,Int.cast_one]
    unfold fourth;constructor <;> linarith [root_bounds.1,root_bounds.2]
  rw [near,h,Int.cast_one,abs_of_nonpos (by unfold fourth;linarith [root_bounds.2])]
  unfold lag;ring

set_option maxHeartbeats 1600000 in
theorem finite27 {x : ℝ} (h : (x = gold ∨ x = beta ∨ x = gamma) ∨ x = fourth)
    (q : ℕ) (hq : 0 < q) (hu : q ≤ 7) (ne : x = fourth → q ≠ 3) :
    peak < (q+1:ℝ)*chord (near (q*x)) := by
  have l : 2.2360679 < √5 := by nlinarith [sqrt5sq,Real.sqrt_nonneg 5]
  have u : √5 < 2.236068 := by nlinarith [sqrt5sq]
  rcases h with (rfl|rfl|rfl)|rfl
  · interval_cases q
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 33333/100000 by norm_num)
      · apply small_near _ _ 0 <;> unfold gold <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 23606/100000 by norm_num)
      · apply small_near _ _ 0 <;> unfold gold <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 14589/100000 by norm_num)
      · apply small_near _ _ 1 <;> unfold gold <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 33333/100000 by norm_num)
      · apply small_near _ _ 1 <;> unfold gold <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 9016/100000 by norm_num)
      · apply small_near _ _ 1 <;> unfold gold <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 29179/100000 by norm_num)
      · apply small_near _ _ 2 <;> unfold gold <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 32623/100000 by norm_num)
      · apply small_near _ _ 2 <;> unfold gold <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
  · interval_cases q
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 27639/100000 by norm_num)
      · apply small_near _ _ 0 <;> unfold beta <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 33333/100000 by norm_num)
      · apply small_near _ _ 0 <;> unfold beta <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 17081/100000 by norm_num)
      · apply small_near _ _ 0 <;> unfold beta <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 10557/100000 by norm_num)
      · apply small_near _ _ 1 <;> unfold beta <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 33333/100000 by norm_num)
      · apply small_near _ _ 1 <;> unfold beta <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 33333/100000 by norm_num)
      · apply small_near _ _ 1 <;> unfold beta <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 6524/100000 by norm_num)
      · apply small_near _ _ 1 <;> unfold beta <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
  · interval_cases q
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 33333/100000 by norm_num)
      · apply small_near _ _ 0 <;> unfold gamma <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 16035/100000 by norm_num)
      · apply small_near _ _ 0 <;> unfold gamma <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 25946/100000 by norm_num)
      · apply small_near _ _ 1 <;> unfold gamma <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 32071/100000 by norm_num)
      · apply small_near _ _ 1 <;> unfold gamma <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 9910/100000 by norm_num)
      · apply small_near _ _ 2 <;> unfold gamma <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 33333/100000 by norm_num)
      · apply small_near _ _ 2 <;> unfold gamma <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 6125/100000 by norm_num)
      · apply small_near _ _ 2 <;> unfold gamma <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
  · interval_cases q
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 29568/100000 by norm_num)
      · apply small_near _ _ 0 <;> unfold fourth <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 33333/100000 by norm_num)
      · apply small_near _ _ 0 <;> unfold fourth <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · exact False.elim (ne rfl rfl)
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 18274/100000 by norm_num)
      · apply small_near _ _ 1 <;> unfold fourth <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 33333/100000 by norm_num)
      · apply small_near _ _ 1 <;> unfold fourth <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 22588/100000 by norm_num)
      · apply small_near _ _ 1 <;> unfold fourth <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
    · apply certified (by positivity) (near_half _) (show (0:ℝ) ≤ 6980/100000 by norm_num)
      · apply small_near _ _ 2 <;> unfold fourth <;> norm_num <;> linarith only [l,u]
      · norm_num;linarith only [l]
theorem protective {s x : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1)
    (h : (x = gold ∨ x = beta ∨ x = gamma) ∨ x = fourth) (q : ℕ) (hq : 0 < q)
    (ne : x = fourth → q ≠ 3) : Cstar < (q+1:ℝ)*arc s (near (q*x)) := by
  let d := near (q*x)
  have H : peak < (q+1:ℝ)*chord d := by
    rcases lt_or_ge q 8 with hh|hh
    · exact finite27 h q hq (by omega) ne
    exact uniform_large q d (by exact_mod_cast hh) (near_nn _) (near_half _) (uniform_forms h q hq)
  have hp : 0 < d := by
    have hz : 0 ≤ d := near_nn _
    rcases hz.eq_or_lt with e|e
    · rw [← e,chord,mul_zero,sin_zero,mul_zero,mul_zero] at H
      exact False.elim ((show 0 < peak by unfold peak; positivity).not_ge H.le)
    exact e
  have a : arc 1 d ≤ arc s d := by
    rcases hu.eq_or_lt with rfl|hr
    · exact le_rfl
    exact (arc_dec hp (near_half _) hs le_rfl hr).le
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left a (by positivity))
  rw [arc_sin (by norm_num),mul_one,← mul_div_assoc,lt_div_iff₀ pi_pos,Cstar,div_mul_eq_mul_div]
  unfold peak chord at H
  rw [div_lt_iff₀ (by positivity : 0 < √5)] at H ⊢
  linarith
end GoldenMobius