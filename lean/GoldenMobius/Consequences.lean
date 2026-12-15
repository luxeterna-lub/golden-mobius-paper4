module
public import GoldenMobius.Circle.Transition
public import GoldenMobius.Cubic.Cusick
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Filter Topology

theorem arc_continuous : Continuous (fun p : ℝ × ℝ => arc p.1 p.2) := by
  unfold arc
  exact continuous_snd.mul (continuous_sinc.comp (by fun_prop))

theorem prasad_shift (x : ℝ) :
    prasad x = infPos (fun k => (k:ℝ)*delta (k+1) x) := by
  have nn (q : ℕ) (hq : 0 < q) : 0 ≤ (q:ℝ)*delta (q+1) x := by
    obtain ⟨i,_,he⟩ := (least_spec (show 2 ≤ q+1 by omega) (fun k => near (k*x))).1
    rw [delta,he]
    exact mul_nonneg (Nat.cast_nonneg _) (near_nn _)
  apply le_antisymm
  · apply (infPos_spec nn _).mpr
    intro q hq
    obtain ⟨i,hi,he⟩ := (least_spec (show 2 ≤ q+1 by omega) (fun k => near (k*x))).1
    have hh := (product_spec x _).mp le_rfl i hi.1
    rw [reduced] at hh
    rw [delta,he]
    exact hh.trans (mul_le_mul_of_nonneg_right (by gcongr; omega) (near_nn _))
  · apply (product_spec x _).mpr
    intro q hq
    rw [reduced]
    obtain ⟨_,hl⟩ := least_spec (show 2 ≤ q+1 by omega) (fun k => near (k*x))
    exact ((infPos_spec nn _).mp le_rfl q hq).trans
      (mul_le_mul_of_nonneg_left (hl q hq (by omega)) (Nat.cast_nonneg _))

-- The full finite attainment set for the fourth reflection pair.
theorem fourth_attainment {s x : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (hx : near x = fourth)
    (q : ℕ) (hq : 0 < q) :
    As s x = (q+1:ℝ)*arc s (near (q*x)) ↔ q = 3 ∧ critical ≤ s := by
  rw [exceptional_value hs hu hx,← reduced x q,hx]
  by_cases h : q = 3
  · subst q
    norm_num only [Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num,exceptional]
    change min Cstar (path s) = path s ↔ True ∧ critical ≤ s
    rw [min_eq_right_iff, true_and]
    obtain ⟨l,r,e⟩ := critical_spec
    constructor
    · intro b
      by_contra! v
      linarith [path_strict hs (by linarith : critical ≤ 1) v]
    intro b
    rcases b.eq_or_lt with rfl|v
    · exact e.le
    linarith [path_strict (by linarith : 0 ≤ critical) hu v]
  · exact iff_of_false (((min_le_left _ _).trans_lt
      (protective hs hu (Or.inr rfl) q hq (fun _ => h))).ne) (fun a => h a.1)

theorem reflected_constant {t : ℝ} (h : Plastic t) :
    (∀ n, 0 < n → sharp2 t < score2 (1-t) (1-t^2) n) ∧
    infPos (score2 (1-t) (1-t^2)) = sharp2 t ∧
    liminf (score2 (1-t) (1-t^2)) atTop = sharp2 t := by
  have e : score2 (1-t) (1-t^2) = score2 t (t^2) := by
    funext n
    rw [score2,err_flip,score2]
  rw [e]
  exact plastic_constant h
end GoldenMobius
