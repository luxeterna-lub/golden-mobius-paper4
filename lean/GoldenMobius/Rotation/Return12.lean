module
public import GoldenMobius.Circle.Tail
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset
def Hit (x : ℝ) (j : ℕ) := ∃ n : ℤ, 0 ≤ x+j*gold-n ∧ x+j*gold-n < 1/12
def ret (x : ℝ) : ℕ :=
  if x < 1/12-(8*gold-3) then 8 else if 5-13*gold ≤ x then 13 else 21

theorem fine : 381966/1000000 < gold ∧ gold < 381967/1000000 := by
  unfold gold
  constructor <;> nlinarith [sqrt5sq,Real.sqrt_nonneg 5]

theorem miss (x : ℝ) (l : 0 ≤ x) (h : x < 1/12) (j : ℕ) (a : 1 ≤ j) (b : j < 21)
    (c : Hit x j) : j = 8 ∨ j = 13 := by
  obtain ⟨n,h1,h2⟩ := c
  have u := fine.1
  have v := fine.2
  interval_cases j <;> norm_num at h1 h2 ⊢
  · have hn : (0:ℝ) < n ∧ (n:ℝ) < 1 := by constructor <;> linarith
    have : (0:ℤ) < n ∧ n < 1 := by exact_mod_cast hn
    omega
  · have hn : (0:ℝ) < n ∧ (n:ℝ) < 1 := by constructor <;> linarith
    have : (0:ℤ) < n ∧ n < 1 := by exact_mod_cast hn
    omega
  · have hn : (1:ℝ) < n ∧ (n:ℝ) < 2 := by constructor <;> linarith
    have : (1:ℤ) < n ∧ n < 2 := by exact_mod_cast hn
    omega
  · have hn : (1:ℝ) < n ∧ (n:ℝ) < 2 := by constructor <;> linarith
    have : (1:ℤ) < n ∧ n < 2 := by exact_mod_cast hn
    omega
  · have hn : (1:ℝ) < n ∧ (n:ℝ) < 2 := by constructor <;> linarith
    have : (1:ℤ) < n ∧ n < 2 := by exact_mod_cast hn
    omega
  · have hn : (2:ℝ) < n ∧ (n:ℝ) < 3 := by constructor <;> linarith
    have : (2:ℤ) < n ∧ n < 3 := by exact_mod_cast hn
    omega
  · have hn : (2:ℝ) < n ∧ (n:ℝ) < 3 := by constructor <;> linarith
    have : (2:ℤ) < n ∧ n < 3 := by exact_mod_cast hn
    omega
  · have hn : (3:ℝ) < n ∧ (n:ℝ) < 4 := by constructor <;> linarith
    have : (3:ℤ) < n ∧ n < 4 := by exact_mod_cast hn
    omega
  · have hn : (3:ℝ) < n ∧ (n:ℝ) < 4 := by constructor <;> linarith
    have : (3:ℤ) < n ∧ n < 4 := by exact_mod_cast hn
    omega
  · have hn : (4:ℝ) < n ∧ (n:ℝ) < 5 := by constructor <;> linarith
    have : (4:ℤ) < n ∧ n < 5 := by exact_mod_cast hn
    omega
  · have hn : (4:ℝ) < n ∧ (n:ℝ) < 5 := by constructor <;> linarith
    have : (4:ℤ) < n ∧ n < 5 := by exact_mod_cast hn
    omega
  · have hn : (5:ℝ) < n ∧ (n:ℝ) < 6 := by constructor <;> linarith
    have : (5:ℤ) < n ∧ n < 6 := by exact_mod_cast hn
    omega
  · have hn : (5:ℝ) < n ∧ (n:ℝ) < 6 := by constructor <;> linarith
    have : (5:ℤ) < n ∧ n < 6 := by exact_mod_cast hn
    omega
  · have hn : (6:ℝ) < n ∧ (n:ℝ) < 7 := by constructor <;> linarith
    have : (6:ℤ) < n ∧ n < 7 := by exact_mod_cast hn
    omega
  · have hn : (6:ℝ) < n ∧ (n:ℝ) < 7 := by constructor <;> linarith
    have : (6:ℤ) < n ∧ n < 7 := by exact_mod_cast hn
    omega
  · have hn : (6:ℝ) < n ∧ (n:ℝ) < 7 := by constructor <;> linarith
    have : (6:ℤ) < n ∧ n < 7 := by exact_mod_cast hn
    omega
  · have hn : (7:ℝ) < n ∧ (n:ℝ) < 8 := by constructor <;> linarith
    have : (7:ℤ) < n ∧ n < 8 := by exact_mod_cast hn
    omega
  · have hn : (7:ℝ) < n ∧ (n:ℝ) < 8 := by constructor <;> linarith
    have : (7:ℤ) < n ∧ n < 8 := by exact_mod_cast hn
    omega

theorem first_return (x : ℝ) (l : 0 ≤ x) (h : x < 1/12) :
    Hit x (ret x) ∧ (∀ j, 0 < j → Hit x j → ret x ≤ j) ∧
    (ret x = 8 ∨ ret x = 13 ∨ ret x = 21) := by
  have u := fine.1
  have v := fine.2
  have no8 (a : ¬x < 1/12-(8*gold-3)) : ¬Hit x 8 := by
    rintro ⟨n,A,B⟩
    norm_num at A B
    have z : (3:ℝ) < n ∧ (n:ℝ) < 4 := by constructor <;> linarith
    have : (3:ℤ) < n ∧ n < 4 := by exact_mod_cast z
    omega
  have no13 (a : ¬5-13*gold ≤ x) : ¬Hit x 13 := by
    rintro ⟨n,A,B⟩
    norm_num at A B
    have z : (4:ℝ) < n ∧ (n:ℝ) < 5 := by constructor <;> linarith
    have : (4:ℤ) < n ∧ n < 5 := by exact_mod_cast z
    omega
  unfold ret
  split
  · refine ⟨⟨3,by norm_num;linarith,by norm_num;linarith⟩,?_,by decide⟩
    intro j hj hh
    by_contra! r
    have := miss x l h j hj (by omega) hh
    omega
  next a =>
    split
    · refine ⟨⟨5,by norm_num;linarith,by norm_num;linarith⟩,?_,by decide⟩
      intro j hj hh
      by_contra! r
      rcases miss x l h j hj (by omega) hh with rfl|rfl
      · exact no8 a hh
      omega
    next b =>
      refine ⟨⟨8,by norm_num;linarith,by norm_num;linarith⟩,?_,by decide⟩
      intro j hj hh
      by_contra! r
      rcases miss x l h j hj r hh with rfl|rfl
      · exact no8 a hh
      exact no13 b hh

def binFloor (i : ℕ) := 12*i*381966/1000000
def stepBin (i : ℕ) := if binFloor (i+8) < binFloor i+37 then 8 else
  if binFloor i+60 ≤ binFloor (i+13) then 13 else 21
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem cert : ∀ i : Fin 246, let k := i.val
    binFloor k*1000000 ≤ 12*k*381966 ∧ 12*k*381967 < (binFloor k+1)*1000000 := by decide

theorem floor_cert (k : ℕ) (hk : k < 246) : ⌊12*k*gold⌋ = (binFloor k:ℤ) := by
  obtain ⟨a,b⟩ := cert ⟨k,hk⟩
  have l : (binFloor k:ℝ)*1000000 ≤ 12*k*381966 := by exact_mod_cast a
  have u : 12*(k:ℝ)*381967 < (binFloor k+1:ℝ)*1000000 := by exact_mod_cast b
  rw [Int.floor_eq_iff,Int.cast_natCast]
  constructor <;> linarith [mul_le_mul_of_nonneg_left fine.1.le (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left fine.2.le (Nat.cast_nonneg (α := ℝ) k)]

def localX (i : ℕ) := Int.fract (12*i*gold)/12
theorem coded (i : ℕ) (hi : i < 233) : ret (localX i) = stepBin i := by
  have e8 : localX i < 1/12-(8*gold-3) ↔ binFloor (i+8) < binFloor i+37 := by
    rw [← Int.ofNat_lt,← floor_cert (i+8) (by omega),Int.floor_lt]
    unfold localX Int.fract
    rw [floor_cert i (by omega)]
    push_cast
    constructor <;> intro <;> linarith
  have e13 : 5-13*gold ≤ localX i ↔ binFloor i+60 ≤ binFloor (i+13) := by
    rw [← Int.ofNat_le,← floor_cert (i+13) (by omega),Int.le_floor]
    unfold localX Int.fract
    rw [floor_cert i (by omega)]
    push_cast
    constructor <;> intro <;> linarith
  simp only [ret,stepBin,e8,e13]

def gaps (f : ℕ → ℕ) := ((List.range 233).filter (fun i => decide (i+f i < 233))).map f
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem counts : let L := gaps stepBin
    (L.count 8,L.count 13,L.count 21) = (75,128,18) := by decide
theorem bin_returns (i : ℕ) (hi : i < 233) :
    Hit (localX i) (stepBin i) ∧ ∀ j, 0 < j → Hit (localX i) j → stepBin i ≤ j := by
  rw [← coded i hi]
  have h := first_return (localX i) (div_nonneg (Int.fract_nonneg _) (by norm_num))
    (div_lt_div_of_pos_right (Int.fract_lt_one _) (by norm_num))
  exact ⟨h.1,h.2.1⟩

theorem histogram : let L := gaps (fun i => ret (localX i))
    (L.count 8,L.count 13,L.count 21) = (75,128,18) := by
  have eq : gaps (fun i => ret (localX i)) = gaps stepBin := by
    unfold gaps
    have hh : (List.range 233).filter (fun i => decide (i+ret (localX i) < 233)) =
        (List.range 233).filter (fun i => decide (i+stepBin i < 233)) := by
      apply List.filter_congr
      intro i hi
      rw [coded i (List.mem_range.mp hi)]
    rw [hh]
    apply List.map_congr_left
    intro i hi
    exact coded i (List.mem_range.mp (List.mem_filter.mp hi).1)
  rw [eq]
  exact counts
end GoldenMobius