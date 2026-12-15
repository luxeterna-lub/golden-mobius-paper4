module
public import GoldenMobius.Circle.Arc
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset

def partialSin (x : ℝ) (k : ℕ) :=
  ∑ i ∈ range k, (-1:ℝ)^i * (x^(2*i+1) / (Nat.factorial (2*i+1):ℝ))

theorem taylor_bounds {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    partialSin x 10 / x ≤ sinc x ∧ sinc x ≤ partialSin x 9 / x := by
  let f := fun i : ℕ => x^(2*i+1) / (Nat.factorial (2*i+1):ℝ)
  have h : Antitone f := by
    intro i j le
    have hj : 2*i+1 ≤ 2*j+1 := by omega
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx.le hu hj)
      (by exact_mod_cast Nat.factorial_pos (2*i+1)) (by exact_mod_cast Nat.factorial_le hj)
  have hh : Filter.Tendsto (fun n => ∑ i ∈ range n, (-1:ℝ)^i * f i) Filter.atTop
      (nhds (sin x)) := by
    simpa only [f,← mul_div_assoc] using (hasSum_sin x).tendsto_sum_nat
  rw [sinc_of_ne_zero hx.ne']
  exact ⟨div_le_div_of_nonneg_right (h.alternating_series_le_tendsto hh 5) hx.le,
    div_le_div_of_nonneg_right (h.tendsto_le_alternating_series hh 4) hx.le⟩

theorem root_fine : 2.236067977499789696 < √5 ∧ √5 < 2.236067977499789697 := by
  constructor <;> nlinarith [sqrt5sq,Real.sqrt_nonneg 5]

set_option maxHeartbeats 3000000 in
theorem degree18 : let x : ℝ := 0.246316105378969
    1 < 4*0.112942001776332392*(partialSin x 10 / x)*2.236067977499789696 := by
  norm_num [partialSin,sum_range_succ,Nat.factorial]

set_option maxHeartbeats 3000000 in
theorem degree16 : let x : ℝ := 0.246316105382516
    4*0.112942001776332393*(partialSin x 9 / x)*2.236067977499789697 < 1 := by
  norm_num [partialSin,sum_range_succ,Nat.factorial]

theorem bracket : Cstar < path 0.69420454955 ∧ path 0.69420454956 < Cstar := by
  have lp : 0 < lag := by linarith [lag_bound.1]
  obtain ⟨a,b⟩ := lag_bound
  obtain ⟨l,r⟩ := root_fine
  have up : π*0.69420454955*lag < 0.246316105378969 := by
    linarith only [mul_lt_mul_of_pos_right pi_lt_d20 lp,b]
  have lo : 0.246316105382516 < π*0.69420454956*lag := by
    linarith only [mul_lt_mul_of_pos_right pi_gt_d20 lp,a]
  have piB : π*0.69420454956*lag ≤ π := by
    linarith only [mul_lt_mul_of_pos_left b pi_pos,pi_pos]
  unfold Cstar path arc
  constructor
  · rw [div_lt_iff₀ (by positivity : 0 < √5),← mul_assoc 4]
    have h := (taylor_bounds (by norm_num : (0:ℝ) < 0.246316105378969) (by norm_num)).1.trans
      (sinc_dec (by positivity) (by linarith [pi_gt_three]) up).le
    have hl := degree18
    dsimp only at hl
    refine lt_of_lt_of_le hl ?_
    have hp : 0 < partialSin 0.246316105378969 10 / 0.246316105378969 := by linarith only [hl]
    have hp2 := hp.trans_le h
    gcongr
  · rw [lt_div_iff₀ (by positivity : 0 < √5),← mul_assoc 4]
    have h := (sinc_dec (by norm_num) piB lo).le.trans
      (taylor_bounds (by norm_num : (0:ℝ) < 0.246316105382516) (by norm_num)).2
    have hu := degree16
    dsimp only at hu
    refine lt_of_le_of_lt ?_ hu
    have hn : 0 ≤ sinc (π*0.69420454956*lag) := by
      apply (sinc_pos _).le
      rw [abs_of_nonneg (by positivity)]
      linarith only [mul_lt_mul_of_pos_left b pi_pos,pi_pos]
    have ht := hn.trans h
    gcongr

theorem threshold : ∃! s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ path s = Cstar := by
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc'
    (by norm_num : (0.69420454955:ℝ) ≤ 0.69420454956) path_cont.continuousOn
    (show Cstar ∈ Set.Icc _ _ from ⟨bracket.2.le,bracket.1.le⟩)
  have sl : 0 ≤ s := by linarith [hs.1]
  have sr : s ≤ 1 := by linarith [hs.2]
  refine ⟨s,⟨sl,sr,he⟩,?_⟩
  rintro v ⟨vl,vr,ve⟩
  rcases lt_trichotomy v s with h|h|h
  · linarith [path_strict vl sr h]
  · exact h
  linarith [path_strict sl vr h]

def critical : ℝ := threshold.exists.choose
theorem critical_spec : 0.69420454955 < critical ∧ critical < 0.69420454956 ∧
    path critical = Cstar := by
  obtain ⟨l,r,e⟩ : 0 ≤ critical ∧ critical ≤ 1 ∧ path critical = Cstar :=
    threshold.exists.choose_spec
  refine ⟨?_,?_,e⟩
  · by_contra! H
    rcases H.eq_or_lt with he|he
    · rw [he] at e;linarith [bracket.1]
    linarith [bracket.1,path_strict l (by norm_num) he]
  by_contra! H
  rcases H.eq_or_lt with he|he
  · rw [← he] at e;linarith [bracket.2]
  linarith [bracket.2,path_strict (by norm_num) r he]
end GoldenMobius