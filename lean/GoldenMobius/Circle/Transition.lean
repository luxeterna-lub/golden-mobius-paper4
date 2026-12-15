module
public import GoldenMobius.Circle.Exceptional
public import GoldenMobius.Circle.Threshold
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset

theorem screened {s x : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (h : Cstar ≤ As s x) :
    (Six x ∨ near x = fourth) ∧ As s x ≤ Cstar := by
  have L (q : ℕ) (hq : 0 < q) : As s x ≤ (q+1:ℝ)*near (q*near x) :=
    ((score_spec hs hu x _).mp le_rfl q hq).trans
      (mul_le_mul_of_nonneg_left (arc_le (near_nn _)) (by positivity))
  have c : 4/9 ≤ Cstar := by
    rw [Cstar,le_div_iff₀ (by positivity : 0 < √5)]
    linarith [root_bounds.2]
  have g (q : ℕ) (hq : 0 < q) := (c.trans h).trans (L q hq)
  have G : Guard (near x) := Or.inl g
  have uniq {w : ℝ} {q r i j : ℕ} {p a b d : ℤ} (A : Side w (near x) q r p a)
      (B : Side (-w) (-near x) i j b d) : near x = w ∧ As s x ≤ Cstar := by
    have e := (squeeze_side G A).antisymm (neg_le_neg_iff.mp (squeeze_side (flip G) B))
    rw [← e] at A
    exact ⟨e,(le_div_iff₀ (by positivity : 0 < √5)).mpr (asymptotic_bound G A L)⟩
  rcases sieve23 _ (near_nn x) (near_half x) (fun q hq _ => g q hq) with a|a|a|a
  · obtain ⟨A,B⟩ := beta_sides (near x) (by linarith [a.1]) (by linarith [a.2])
    obtain ⟨e,v⟩ := uniq A B
    exact ⟨Or.inl (Or.inr (Or.inl e)),v⟩
  · obtain ⟨A,B⟩ := fourth_sides (near x) (by linarith [a.1]) (by linarith [a.2])
    obtain ⟨e,v⟩ := uniq A B
    exact ⟨Or.inr e,v⟩
  · obtain ⟨A,B⟩ := gold_sides (near x) (by linarith [a.1]) (by linarith [a.2])
    obtain ⟨e,v⟩ := uniq A B
    exact ⟨Or.inl (Or.inl e),v⟩
  · obtain ⟨A,B⟩ := gamma_sides (near x) (by linarith [a.1]) (by linarith [a.2])
    obtain ⟨e,v⟩ := uniq A B
    exact ⟨Or.inl (Or.inr (Or.inr e)),v⟩

theorem maximum_bound {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (x : ℝ) : As s x ≤ Cstar := by
  rcases le_total (As s x) Cstar with h|h
  · exact h
  exact (screened hs hu h).2

theorem first_three {s x : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (a : Six x) :
    As s x = Cstar ∧ ∀ q : ℕ, 0 < q → Cstar < (q+1:ℝ)*arc s (near (q*x)) := by
  have H : near x ≠ fourth := by
    intro h
    unfold Six at a
    rw [h] at a
    unfold fourth gold beta gamma at a
    rcases a with a|a|a <;> linarith [root_bounds.1,root_bounds.2]
  have p := fun q hq => protective hs hu (Or.inl a) q hq (fun e => (H e).elim)
  refine ⟨(maximum_bound hs hu _).antisymm ((score_spec hs hu x _).mpr fun q hq => (p q hq).le),?_⟩
  intro q hq
  simpa only [reduced] using p q hq

theorem exceptional_value {s x : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (h : near x = fourth) :
    As s x = min Cstar (path s) := by
  have a := (score_spec hs hu x _).mp le_rfl 3 (by decide)
  rw [h] at a
  norm_num only [Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num,exceptional] at a
  refine (le_min (maximum_bound hs hu _) a).antisymm ((score_spec hs hu x _).mpr ?_)
  intro q hq
  rw [h]
  by_cases e : q = 3
  · rw [e]
    norm_num only [Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num,exceptional]
    exact min_le_right _ _
  exact (min_le_left _ _).trans (protective hs hu (Or.inr rfl) q hq (fun _ => e)).le

theorem fourth_value {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    As s fourth = min Cstar (4*arc s (1-3*fourth)) :=
  exceptional_value hs hu (near_small (by unfold fourth;linarith [root_bounds.1])
    (by unfold fourth;linarith [root_bounds.2]))

theorem transition {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    (⨆ x : ℝ, As s x) = Cstar ∧
    (∀ x, As s x = Cstar ↔ Six x ∨ (near x = fourth ∧ s ≤ critical)) := by
  have hg : As s gold = Cstar := (first_three hs hu (x := gold) (Or.inl
    (near_small (by linarith [g_bounds.1]) (by linarith [g_bounds.2])))).1
  have he := critical_spec.2.2
  constructor
  · exact le_antisymm (ciSup_le (maximum_bound hs hu))
      (hg ▸ le_ciSup (f := As s) ⟨Cstar,by rintro _ ⟨x,rfl⟩; exact maximum_bound hs hu _⟩ gold)
  intro x
  constructor
  · intro h
    rcases (screened hs hu h.ge).1 with a|a
    · exact Or.inl a
    refine Or.inr ⟨a,?_⟩
    rw [exceptional_value hs hu a] at h
    by_contra! bad
    linarith [path_strict (by linarith [critical_spec.1]) hu bad,min_le_right Cstar (path s)]
  rintro (a|⟨a,b⟩)
  · exact (first_three hs hu a).1
  rw [exceptional_value hs hu a,min_eq_left]
  rcases b.eq_or_lt with rfl|l
  · exact he.ge
  linarith [path_strict hs (by linarith [critical_spec.2.1]) l]

theorem reflection_pair (x y : ℝ) (_l : 0 ≤ y) (r : y ≤ 1/2) :
    near x = y ↔ Int.fract x = y ∨ Int.fract x = 1-y := by
  rw [near,abs_sub_round_eq_min]
  rcases le_total (Int.fract x) (1-Int.fract x) with h|h
  · rw [min_eq_left h]
    exact ⟨Or.inl,fun e => by rcases e with e|e <;> linarith⟩
  rw [min_eq_right h]
  constructor
  · intro e;right;linarith
  rintro (e|e) <;> linarith
end GoldenMobius