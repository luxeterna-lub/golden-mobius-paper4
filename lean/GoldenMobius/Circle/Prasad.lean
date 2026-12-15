module
public import GoldenMobius.Circle.Forms
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset
def infPos (f : ℕ → ℝ) := ⨅ i : ℕ, f (i+1)
theorem infPos_spec {f : ℕ → ℝ} (hn : ∀ k, 0 < k → 0 ≤ f k) (a : ℝ) :
    a ≤ infPos f ↔ ∀ k, 0 < k → a ≤ f k := by
  have hb : BddBelow (Set.range (fun i : ℕ => f (i+1))) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact hn _ (by omega)
  constructor
  · intro h k hk
    cases k with
    | zero => omega
    | succ i => exact h.trans (ciInf_le hb i)
  · exact fun h => le_ciInf fun i => h _ (by omega)

theorem near_small {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1/2) : near x = x := by
  have h : Int.fract x = x := Int.fract_eq_self.mpr ⟨a,by linarith⟩
  rw [near,abs_sub_round_eq_min,h,min_eq_left (by linarith)]

def prasad (x : ℝ) := infPos (fun k => k*near (k*x))
theorem product_spec (x a : ℝ) : a ≤ prasad x ↔ ∀ k : ℕ, 0 < k → a ≤ k*near (k*near x) := by
  simp only [reduced]
  exact infPos_spec (fun k _ => mul_nonneg (Nat.cast_nonneg _) (near_nn _)) a

theorem gold_lower (k : ℕ) (hk : 0 < k) : gold ≤ k*near (k*gold) := by
  have a := g_bounds.1
  have b := g_bounds.2
  by_cases h : k = 1
  · rw [h,Nat.cast_one,one_mul,one_mul,near_small (by linarith) (by linarith)]
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  by_contra! bad
  have d := near_nn (k*gold)
  have hd : near (k*gold) < 1/5 := by nlinarith
  have A := mul_lt_mul_of_pos_left bad (by positivity : 0 < √5)
  have B : √5*gold < 9/10 := by nlinarith [root_bounds.2]
  nlinarith [gold_form k hk]

theorem prasad_only {x : ℝ} (h : gold ≤ prasad x) : near x = gold := by
  have H := (product_spec x gold).mp h
  have G : Guard (near x) := Or.inr fun k hk => g_bounds.1.le.trans (H k hk)
  have u (k : ℕ) (p : ℤ) (hk : 0 < k) : 19/50 < k*|k*near x-p| :=
    g_bounds.1.trans_le ((H k hk).trans (mul_le_mul_of_nonneg_left (near_le _ p) (by positivity)))
  have a := u 1 0 (by decide)
  have b := u 2 1 (by decide)
  have c := u 5 2 (by decide)
  have d := u 8 3 (by decide)
  norm_num at a b c d
  have l := near_nn x
  have r := near_half x
  rw [abs_of_nonneg l] at a
  rw [abs_of_nonpos (by linarith)] at b
  apply gold_only _ G
  · rw [abs_of_nonneg (by linarith)] at d
    linarith
  rcases le_total (5*near x-2) 0 with hc|hc
  · linarith
  rw [abs_of_nonneg hc] at c
  linarith

theorem prasad_max (x : ℝ) :
    prasad x ≤ gold ∧ (prasad x = gold ↔ near x = gold) := by
  have hu : prasad x ≤ near x := by
    have h := (product_spec x _).mp le_rfl 1 (by decide)
    rw [reduced,Nat.cast_one,one_mul,one_mul] at h
    exact h
  have hm : prasad x ≤ gold := by
    by_contra! h
    linarith [prasad_only h.le]
  refine ⟨hm,?_⟩
  constructor
  · exact fun h => prasad_only h.ge
  intro h
  apply hm.antisymm
  rw [product_spec,h]
  exact gold_lower

theorem prasad_sup : (⨆ x : ℝ, prasad x) = gold := by
  have h : prasad gold = gold := (prasad_max _).2.mpr
    (near_small (by linarith [g_bounds.1]) (by linarith [g_bounds.2]))
  exact le_antisymm (ciSup_le fun x => (prasad_max x).1)
    (h ▸ le_ciSup (f := prasad) ⟨gold, by rintro _ ⟨x,rfl⟩; exact (prasad_max x).1⟩ gold)
end GoldenMobius