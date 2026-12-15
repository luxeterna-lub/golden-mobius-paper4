module
public import GoldenMobius.Rotation.Return12
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset

theorem origin12 (i : ℕ) :
    localX i = Int.fract (i*gold) - cell 12 (i*gold)/12 := by
  have H : Int.fract (12*i*gold) = Int.fract (Int.fract (i*gold)*(12:ℕ)) := by
    rw [show Int.fract (i*gold)*(12:ℕ) = 12*i*gold-((12*⌊i*gold⌋:ℤ):ℝ) by
      unfold Int.fract;push_cast;ring,Int.fract_sub_intCast]
  unfold localX cell
  rw [H]
  generalize Int.fract (i*gold) = x
  unfold Int.fract
  push_cast;ring

theorem same_bin (i j : ℕ) : Hit (localX i) j ↔
    cell 12 ((↑(i+j:ℕ):ℝ)*gold) = cell 12 (i*gold) := by
  let p := cell 12 (i*gold)
  have hs : 0 ≤ (p:ℝ) ∧ (p:ℝ)+1 ≤ 12 := by
    obtain ⟨l,r⟩ := mem_Ico.mp (cell_mem (by decide : 0 < (12:ℕ)) (i*gold))
    exact ⟨by exact_mod_cast l,by exact_mod_cast (show p+1 ≤ 12 by unfold p;omega)⟩
  have hx : localX i = i*gold-⌊i*gold⌋-(p:ℝ)/12 := origin12 i
  rw [Hit,hx,Nat.cast_add]
  change _ ↔ ⌊Int.fract (((i:ℝ)+j)*gold)*(12:ℕ)⌋ = p
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · rintro ⟨n,l,r⟩
    have he : ⌊((i:ℝ)+j)*gold⌋ = ⌊i*gold⌋+n := by
      rw [Int.floor_eq_iff,Int.cast_add]
      constructor <;> linarith [hs.1,hs.2]
    rw [Int.fract,he,Int.cast_add]
    constructor <;> linarith
  rintro ⟨l,r⟩
  refine ⟨⌊((i:ℝ)+j)*gold⌋ - ⌊i*gold⌋,?_⟩
  unfold Int.fract at l r
  rw [Int.cast_sub]
  constructor <;> linarith

theorem first_bin (i : ℕ) (hi : i < 233) :
    let label := fun k : ℕ => cell 12 (k*gold)
    label (i+stepBin i) = label i ∧ ∀ j, 0 < j → label (i+j) = label i → stepBin i ≤ j := by
  obtain ⟨a,b⟩ := bin_returns i hi
  exact ⟨(same_bin i _).mp a,fun j hj he => b j hj ((same_bin i _).mpr he)⟩
end GoldenMobius