module
public import GoldenMobius.Circle.Sine
public import GoldenMobius.Circle.Sieve
public import GoldenMobius.Circle.Finite
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset

def J (x : ℝ) := infPos (fun q => (q+1:ℝ)*chord (near (q*x)))
def horizon (x : ℝ) := infPos (fun q => (q+1:ℝ)*chord (delta (q+1) x))
def Six (x : ℝ) := near x = gold ∨ near x = beta ∨ near x = gamma

theorem chord_nn {y : ℝ} (h : 0 ≤ y) (u : y ≤ 1/2) : 0 ≤ chord y := by
  simpa [chord] using chord_mono (le_refl 0) u h
theorem J_spec (x a : ℝ) : a ≤ J x ↔ ∀ q : ℕ, 0 < q →
    a ≤ (q+1:ℝ)*chord (near (q*near x)) := by
  simp only [reduced]
  exact infPos_spec (fun q _ => mul_nonneg (by positivity) (chord_nn (near_nn _) (near_half _))) a

theorem shift (x : ℝ) : J x = horizon x := by
  have nn (q : ℕ) (hq : 0 < q) :
      0 ≤ (q+1:ℝ)*chord (delta (q+1) x) := by
    obtain ⟨i,_,he⟩ := (least_spec (show 2 ≤ q+1 by omega) (fun k => near (k*x))).1
    rw [delta,he]
    exact mul_nonneg (by positivity) (chord_nn (near_nn _) (near_half _))
  apply le_antisymm
  · apply (infPos_spec nn _).mpr
    intro q hq
    obtain ⟨i,hi,he⟩ := (least_spec (show 2 ≤ q+1 by omega) (fun k => near (k*x))).1
    have hh := (J_spec x _).mp le_rfl i hi.1
    rw [reduced] at hh
    rw [delta,he]
    exact hh.trans (mul_le_mul_of_nonneg_right (by gcongr; omega) (chord_nn (near_nn _) (near_half _)))
  · apply (J_spec x _).mpr
    intro q hq
    rw [reduced]
    obtain ⟨⟨i,_,he⟩,hl⟩ := least_spec (show 2 ≤ q+1 by omega) (fun k => near (k*x))
    refine ((infPos_spec nn _).mp le_rfl q hq).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact chord_mono (by rw [delta,he]; exact near_nn _) (near_half _) (hl q hq (by omega))

theorem linear_score (x : ℝ) (q : ℕ) (hq : 0 < q) :
    J x/(2*π) ≤ (q+1:ℝ)*near (q*near x) := by
  have h := (J_spec x _).mp le_rfl q hq
  unfold chord at h
  rw [div_le_iff₀ (by positivity : 0 < 2*π)]
  linarith only [h,mul_le_mul_of_nonneg_left (sin_le (mul_nonneg pi_pos.le (near_nn (q*near x))))
    (show (0:ℝ) ≤ q+1 by positivity)]

theorem J_guard {x : ℝ} (h : peak ≤ J x) :
    ∀ q : ℕ, 0 < q → 4/9 ≤ (q+1:ℝ)*near (q*near x) := by
  intro q hq
  refine le_trans ?_ (linear_score x q hq)
  rw [le_div_iff₀ (by positivity : 0 < 2*π)]
  refine le_trans ?_ h
  rw [peak,le_div_iff₀ (by positivity : 0 < √5)]
  linarith [mul_lt_mul_of_pos_left root_bounds.2 pi_pos,pi_pos]

theorem classify {x : ℝ} (h : peak ≤ J x) : Six x := by
  have g := J_guard h
  have G : Guard (near x) := Or.inl g
  rcases sieve23 _ (near_nn x) (near_half x) (fun q hq _ => g q hq) with a|a|a|a
  · exact Or.inr (Or.inl (beta_only _ G (by linarith [a.1]) (by linarith [a.2])))
  · have bad := (J_spec x peak).mp h 3 (by decide)
    norm_num at bad
    exact False.elim ((eliminated _ a.1 a.2).not_ge bad)
  · exact Or.inl (gold_only _ G (by linarith [a.1]) (by linarith [a.2]))
  · exact Or.inr (Or.inr (gamma_only _ G (by linarith [a.1]) (by linarith [a.2])))

theorem asymptotic_bound {x w : ℝ} {q r : ℕ} {p s : ℤ} (g : Guard x)
    (a : Side x x q r p s) (h : ∀ k : ℕ, 0 < k → w ≤ (k+1:ℝ)*near (k*x)) :
    w*√5 ≤ 1 := by
  by_contra! bad
  obtain ⟨k,hk⟩ := exists_nat_gt ((1+2*w)/(w*√5-1))
  obtain ⟨u,v,i,j,hu,H⟩ := far_side g a k
  have h5 : (5:ℝ) ≤ u := by exact_mod_cast H.base
  have he := (div_lt_iff₀ (by linarith : 0 < w*√5-1)).mp
    (hk.trans_le (show (k:ℝ) ≤ u by exact_mod_cast hu))
  have hh := (h u (by have := H.base; omega)).trans
    (mul_le_mul_of_nonneg_left (near_le _ i) (by positivity))
  rw [abs_sub_comm,abs_of_nonneg H.err] at hh
  have hp : 0 ≤ √5*u-2 := by nlinarith [root_bounds.1]
  linarith only [he,mul_le_mul_of_nonneg_left hh hp,
    mul_le_mul_of_nonneg_left (side_bound H).2 (show (0:ℝ) ≤ u+1 by positivity)]

theorem main_A (x : ℝ) : J x ≤ peak ∧ (J x = peak ↔ Six x) := by
  have hu : J x ≤ peak := by
    by_contra! bad
    have h := classify bad.le
    have G : Guard (near x) := Or.inl (J_guard bad.le)
    have L := linear_score x
    have ht : J x/(2*π)*√5 ≤ 1 := by
      unfold Six at h
      generalize near x = y at G L h
      rcases h with rfl|rfl|rfl
      · exact asymptotic_bound G ( (gold_sides gold (by unfold gold; linarith [root_bounds.1,root_bounds.2])
          (by unfold gold; linarith [root_bounds.1,root_bounds.2] )).1) L
      · exact asymptotic_bound G ( (beta_sides beta (by unfold beta; linarith [root_bounds.1,root_bounds.2])
          (by unfold beta; linarith [root_bounds.1,root_bounds.2] )).1) L
      · exact asymptotic_bound G ( (gamma_sides gamma (by unfold gamma; linarith [root_bounds.1,root_bounds.2])
          (by unfold gamma; linarith [root_bounds.1,root_bounds.2] )).1) L
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*π)] at ht
    rw [peak,div_lt_iff₀ (by positivity : 0 < √5)] at bad
    linarith
  exact ⟨hu,fun e => classify e.ge,fun h => hu.antisymm ((J_spec x _).mpr
    fun q hq => (all_chord h q hq).le)⟩

theorem J_sup : (⨆ x : ℝ, J x) = 2*π/√5 := by
  have he : J gold = peak := (main_A _).2.mpr (Or.inl
    (near_small (by linarith [g_bounds.1]) (by linarith [g_bounds.2])))
  change (⨆ x : ℝ, J x) = peak
  exact le_antisymm (ciSup_le fun x => (main_A x).1)
    (he ▸ le_ciSup (f := J) ⟨peak,by rintro _ ⟨x,rfl⟩; exact (main_A x).1⟩ gold)
end GoldenMobius