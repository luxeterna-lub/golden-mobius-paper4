module
public import GoldenMobius.Cubic.Separation
public import GoldenMobius.Circle.Chord
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset

def raw (B C x y : ℝ) (m : ℕ) :=
  √((B*chord (near (m*x)))^2+(C*chord (near (m*y)))^2)
def sectionMin (B C x y : ℝ) (N : ℕ) := least N (raw B C x y)
def upperW (B C : ℝ) := 2*π*√(B^2+C^2)
def lowerW (B C : ℝ) := 4*min B C

theorem linear_chord (x : ℝ) : 4*near x ≤ chord (near x) ∧ chord (near x) ≤ 2*π*near x := by
  have a := le_sin_mul (show 0 ≤ 2*near x by linarith [near_nn x])
    (by linarith [near_half x])
  rw [show π/2*(2*near x)=π*near x by ring] at a
  unfold chord
  constructor <;> linarith [sin_le (mul_nonneg pi_pos.le (near_nn x))]

theorem compare_raw {B C : ℝ} (b : 0 < B) (c : 0 < C) (x y : ℝ) (m : ℕ) :
    lowerW B C * err x y m ≤ raw B C x y m ∧ raw B C x y m ≤ upperW B C * err x y m := by
  have a := near_nn (m*x)
  have d := near_nn (m*y)
  have ex := (linear_chord (m*x))
  have ey := (linear_chord (m*y))
  have ax := chord_nn a (near_half _)
  have ay := chord_nn d (near_half _)
  have em : 0 ≤ err x y m := a.trans (le_max_left _ _)
  unfold lowerW raw upperW
  constructor
  · rcases le_total (near (m*x)) (near (m*y)) with e|e
    · rw [err,max_eq_right e]
      refine le_trans ?_ (show C*chord (near (m*y)) ≤ _ from
        (le_sqrt (by positivity) (by positivity)).mpr (by linarith [sq_nonneg (B*chord (near (m*x)))]))
      rw [mul_comm 4,mul_assoc]
      exact mul_le_mul (min_le_right _ _) ey.1 (by positivity) c.le
    rw [err,max_eq_left e]
    refine le_trans ?_ (show B*chord (near (m*x)) ≤ _ from
      (le_sqrt (by positivity) (by positivity)).mpr (by linarith [sq_nonneg (C*chord (near (m*y)))]))
    rw [mul_comm 4,mul_assoc]
    exact mul_le_mul (min_le_left _ _) ex.1 (by positivity) b.le
  apply (sqrt_le_left (by positivity)).mpr
  rw [mul_pow (2*π*√(B^2+C^2)),mul_pow (2*π),sq_sqrt (by positivity)]
  have l : chord (near (m*x)) ≤ 2*π*err x y m :=
    ex.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  have r : chord (near (m*y)) ≤ 2*π*err x y m :=
    ey.2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  linarith only [pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left l b.le) 2,
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left r c.le) 2]

theorem raw_bounds {B C t : ℝ} (b : 0 < B) (c : 0 < C) (h : Plastic t) {N : ℕ} (hn : 2 ≤ N) :
    lowerW B C*gold ≤ N*sectionMin B C gold (1-gold) N ∧
    N*sectionMin B C gold (1-gold) N ≤ upperW B C ∧
    lowerW B C*safeC t ≤ √N*sectionMin B C t (t^2) N ∧
    √N*sectionMin B C t (t^2) N ≤ 2*upperW B C := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have L : 0 < lowerW B C := by unfold lowerW; positivity
  have U : 0 < upperW B C := by unfold upperW; positivity
  obtain ⟨⟨m,hm,em⟩,um⟩ := least_spec hn (raw B C gold (1-gold))
  obtain ⟨⟨k,hk,ek⟩,uk⟩ := least_spec hn (raw B C t (t^2))
  unfold sectionMin
  refine ⟨?_,?_,?_,?_⟩
  · rw [em]
    have ha := (compare_raw b c gold (1-gold) m).1
    rw [err,reflected,max_self] at ha
    have hl := (gold_lower m hm.1).trans (mul_le_mul_of_nonneg_right
      (show (m:ℝ) ≤ N by exact_mod_cast hm.2.le) (near_nn _))
    linarith only [mul_le_mul_of_nonneg_left hl L.le,mul_le_mul_of_nonneg_left ha hp.le]
  · obtain ⟨i,hi,ei⟩ := (least_spec hn (fun i => near (i*gold))).1
    have a := (um i hi.1 hi.2).trans (compare_raw b c gold (1-gold) i).2
    rw [err,reflected,max_self,← ei] at a
    have H := (le_div_iff₀ hp).mp (delta_bound hn gold)
    unfold delta at H
    linarith only [mul_le_mul_of_nonneg_left H U.le,mul_le_mul_of_nonneg_left a hp.le]
  · rw [ek]
    have ha := (compare_raw b c t (t^2) k).1
    have h0 : 0 < k := hk.1
    have hl := ((div_le_iff₀ (by positivity : 0 < √(k:ℝ))).mp (separation h k h0)).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (show (k:ℝ) ≤ N by exact_mod_cast hk.2.le))
        (show 0 ≤ err t (t^2) k from (near_nn _).trans (le_max_left _ _)))
    linarith only [mul_le_mul_of_nonneg_left hl L.le,mul_le_mul_of_nonneg_left ha (sqrt_nonneg (N:ℝ))]
  · let M := Nat.sqrt (N-1)
    have H : N ≤ (M+1)^2 := by
      have z : N-1 < (M+1)^2 := Nat.lt_succ_sqrt' _
      omega
    have hm0 : 0 < M := by
      by_contra! e
      have : M = 0 := by omega
      rw [this] at H;norm_num at H;omega
    have hm' : M^2 < N := (Nat.sqrt_le' _).trans_lt (by omega)
    have hc : √(N:ℝ) ≤ 2*M := by
      rw [sqrt_le_left (by positivity)]
      exact_mod_cast (show N ≤ (2*M)^2 by nlinarith)
    obtain ⟨i,hi,hi',hx⟩ := pigeon_pair hm0 hm' t (t^2)
    have e := (uk i hi hi').trans (compare_raw b c t (t^2) i).2
    have z := (lt_div_iff₀ (by positivity : (0:ℝ) < M)).mp hx
    have p : 0 ≤ err t (t^2) i := (near_nn _).trans (le_max_left _ _)
    have q : √(N:ℝ)*err t (t^2) i ≤ 2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left e (sqrt_nonneg (N:ℝ)),mul_le_mul_of_nonneg_left q U.le]

theorem theta {B C t : ℝ} (b : 0 < B) (c : 0 < C) (h : Plastic t) :
    ∃ A Z : ℝ, 0 < A ∧ 0 < Z ∧ ∀ N : ℕ, 2 ≤ N →
      A*√N ≤ sectionMin B C t (t^2) N / sectionMin B C gold (1-gold) N ∧
      sectionMin B C t (t^2) N / sectionMin B C gold (1-gold) N ≤ Z*√N := by
  have L : 0 < lowerW B C := by unfold lowerW;positivity
  have U : 0 < upperW B C := by unfold upperW;positivity
  have a := safe_pos h
  have g : 0 < gold := by linarith [g_bounds.1]
  refine ⟨lowerW B C*safeC t/upperW B C,2*upperW B C/(lowerW B C*gold),by positivity,by positivity,?_⟩
  intro N hn
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨lg,ug,lp,up⟩ := raw_bounds b c h hn
  have pg := pos_of_mul_pos_right ((mul_pos L g).trans_le lg) hp.le
  have sp : 0 < √(N:ℝ) := by positivity
  constructor
  · rw [le_div_iff₀ pg,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ U]
    apply le_of_mul_le_mul_left _ sp
    linarith only [mul_le_mul_of_nonneg_left ug (mul_pos L a).le,mul_le_mul_of_nonneg_right lp U.le,
      congrArg (fun z => z*sectionMin B C gold (1-gold) N*lowerW B C*safeC t) (sq_sqrt hp.le)]
  rw [div_le_iff₀ pg,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (mul_pos L g)]
  apply le_of_mul_le_mul_left _ sp
  linarith only [mul_le_mul_of_nonneg_left lg U.le,mul_le_mul_of_nonneg_right up (mul_pos L g).le,
    congrArg (fun z => z*sectionMin B C gold (1-gold) N*upperW B C) (sq_sqrt hp.le)]
end GoldenMobius