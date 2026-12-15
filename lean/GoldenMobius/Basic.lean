module
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset
def near (x : ℝ) := |x - round x|
theorem near_nn (x : ℝ) : 0 ≤ near x := abs_nonneg _
theorem near_half (x : ℝ) : near x ≤ 1/2 := abs_sub_round _
theorem near_le (x : ℝ) (p : ℤ) : near x ≤ |x-p| := round_le x p
theorem near_neg (x : ℝ) : near (-x) = near x := by
  have aux (y : ℝ) : near (-y) ≤ near y := by
    refine (near_le _ (-round y)).trans ?_
    rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]
    exact le_rfl
  exact le_antisymm (aux x) (by simpa using aux (-x))
theorem near_sub (x : ℝ) (p : ℤ) : near (x-p) = near x := by
  unfold near
  rw [abs_sub_round_eq_min, abs_sub_round_eq_min, Int.fract_sub_intCast]
theorem reflected (x : ℝ) (n : ℕ) : near (n*(1-x)) = near (n*x) := by
  rw [show (n:ℝ)*(1-x) = -(n*x - ((n:ℤ):ℝ)) by push_cast; ring, near_neg, near_sub]
theorem reduced (x : ℝ) (n : ℕ) : near (n*near x) = near (n*x) := by
  have h : near (n*(x-round x)) = near (n*x) := by
    rw [show (n:ℝ)*(x-round x) = n*x-((↑n*round x:ℤ):ℝ) by push_cast; ring, near_sub]
  unfold near at *
  rcases le_total 0 (x - round x) with hp | hp
  · rwa [abs_of_nonneg hp]
  · rw [abs_of_nonpos hp, mul_neg]
    exact (near_neg _).trans h

def least (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  if h : (Ico 1 N).Nonempty then f (exists_min_image _ f h).choose else 0
theorem least_spec {N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℝ) :
    (∃ m, (1 ≤ m ∧ m < N) ∧ least N f = f m) ∧
    ∀ m, 1 ≤ m → m < N → least N f ≤ f m := by
  have h : (Ico 1 N).Nonempty := ⟨1,mem_Ico.mpr ⟨le_rfl,hN⟩⟩
  rw [least,dite_eq_left h]
  have H := (exists_min_image _ f h).choose_spec
  exact ⟨⟨_,mem_Ico.mp H.1,rfl⟩, fun m a b => H.2 m (mem_Ico.mpr ⟨a,b⟩)⟩

def delta (N : ℕ) (x : ℝ) := least N (fun m => near (m*x))
def chord (u : ℝ) := 2 * sin (π*u)
theorem chord_strict {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1/2) (h : a < b) :
    chord a < chord b := by
  have hp := Real.pi_pos
  have hab := mul_lt_mul_of_pos_left h hp
  have hl := mul_nonneg hp.le ha
  have hu := mul_le_mul_of_nonneg_left hb hp.le
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_sin ⟨by linarith,by linarith⟩
    ⟨by linarith,by linarith⟩ hab) (by norm_num)
theorem chord_mono {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1/2) (h : a ≤ b) :
    chord a ≤ chord b := by
  rcases h.eq_or_lt with rfl|hh
  · exact le_rfl
  exact (chord_strict ha hb hh).le

def cell (M : ℕ) (x : ℝ) := ⌊Int.fract x * M⌋
theorem cell_mem {M : ℕ} (h : 0 < M) (x : ℝ) : cell M x ∈ Ico (0:ℤ) M := by
  have h' : (0:ℝ) < M := by exact_mod_cast h
  exact mem_Ico.mpr ⟨Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) h'.le),
    Int.floor_lt.mpr (by push_cast; exact mul_lt_of_lt_one_left h' (Int.fract_lt_one x))⟩
theorem cell_close {M : ℕ} (h : 0 < M) {x y : ℝ} (he : cell M x = cell M y) :
    near (x-y) < 1/(M:ℝ) := by
  have h' : (0:ℝ) < M := by exact_mod_cast h
  refine lt_of_le_of_lt (near_le _ (⌊x⌋ - ⌊y⌋)) ?_
  rw [lt_div_iff₀ h', ← abs_of_pos h', ← abs_mul]
  have hh := Int.abs_sub_lt_one_of_floor_eq_floor (show ⌊Int.fract x * M⌋ = ⌊Int.fract y * M⌋ from he)
  rw [Int.cast_sub, show (x-y-(↑⌊x⌋-↑⌊y⌋))*(M:ℝ) = Int.fract x*M - Int.fract y*M by unfold Int.fract; ring]
  exact hh
end GoldenMobius