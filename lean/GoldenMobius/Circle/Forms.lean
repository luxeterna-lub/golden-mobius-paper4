module
public import GoldenMobius.Circle.Tail
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset
theorem form_lower (x : ℝ) (A B : ℤ) (q : ℕ) (hq : 0 < q)
    (hD : B^2-4*A=5) (hA : 0 < A)
    (hx : A*x^2+B*x+1=0) (hs : |2*A*x+B| = √5) :
    1 ≤ √5*q*near (q*x)+A*near (q*x)^2 := by
  let p := round (q*x)
  let H : ℤ := A*p^2+B*p*q+q^2
  have hh : H ≠ 0 := by
    intro hz
    have he : (2*A*p+B*q)^2 = 5*(q:ℤ)^2 := by
      unfold H at hz
      linear_combination 4*A*hz + (q:ℤ)^2*hD
    have ht : (|(↑(2*A*p+B*q : ℤ):ℝ)|)^2 = (√5*(q:ℝ))^2 := by
      rw [sq_abs,mul_pow,sqrt5sq]
      exact_mod_cast he
    have eq := (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp ht
    apply (show Irrational (√5:ℝ) by norm_num).ne_rational |2*A*p+B*q| q
    rw [Int.cast_abs, Int.cast_natCast, eq, mul_div_cancel_right₀ _ (by positivity)]
  have hw : (1:ℤ) ≤ |H| := by
    have hpos := abs_pos.mpr hh
    omega
  have hr : (1:ℝ) ≤ |(H:ℝ)| := by exact_mod_cast hw
  have fac : (H:ℝ) = (2*A*x+B)*q*(p-q*x)+A*((p:ℝ)-q*x)^2 := by
    unfold H
    push_cast
    linear_combination (q:ℝ)^2*hx
  rw [fac] at hr
  refine hr.trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul,abs_mul,hs,abs_of_nonneg (Nat.cast_nonneg q),abs_sub_comm,abs_mul,
    abs_of_pos (show (0:ℝ) < A by exact_mod_cast hA), abs_of_nonneg (sq_nonneg ((p:ℝ)-q*x)),
    ← sq_abs, abs_sub_comm (p:ℝ)]
  exact le_rfl

theorem gold_form (q : ℕ) (hq : 0 < q) :
    1 ≤ √5*q*near (q*gold)+near (q*gold)^2 := by
  simpa using form_lower gold 1 (-3) q hq (by decide) (by decide)
    (by norm_num; linarith [g_eq]) (by
      unfold gold
      norm_num
      rw [abs_of_neg] <;> linarith [root_bounds.1])

theorem forms {x : ℝ} (h : x = gold ∨ x = beta ∨ x = gamma) (q : ℕ) (hq : 0 < q) :
    1 ≤ √5*q*near (q*x)+11*near (q*x)^2 := by
  rcases h with rfl|rfl|rfl
  · linarith [gold_form q hq,sq_nonneg (near (q*gold))]
  · have H := form_lower beta 5 (-5) q hq (by decide) (by decide)
      (by unfold beta; norm_num; linarith [sqrt5sq])
      (by unfold beta; norm_num; rw [abs_of_neg] <;> linarith [root_bounds.1])
    norm_num at H
    linarith [sq_nonneg (near (q*beta))]
  · have H := form_lower gamma 11 (-7) q hq (by decide) (by decide)
      (by unfold gamma; norm_num; linarith [sqrt5sq])
      (by unfold gamma; norm_num; rw [abs_of_pos] <;> linarith [root_bounds.1])
    norm_num at H
    exact H

theorem gold_sides (y : ℝ) (hl : 3/8 ≤ y) (hr : y ≤ 2/5) :
    Side gold y 5 13 2 5 ∧ Side (-gold) (-y) 8 21 (-3) (-8) := by
  constructor <;> constructor <;> norm_num [gold,gold,abs_le] <;>
    first | constructor <;> linarith [root_bounds.1,root_bounds.2,sqrt5sq] |
            linarith [root_bounds.1,root_bounds.2,sqrt5sq]

theorem gold_only (y : ℝ) (G : Guard y) (hl : 3/8 ≤ y) (hr : y ≤ 2/5) : y = gold := by
  obtain ⟨a,b⟩ := gold_sides y hl hr
  exact (squeeze_side G a).antisymm (neg_le_neg_iff.mp (squeeze_side (flip G) b))

theorem beta_sides (y : ℝ) (hl : 3/11 ≤ y) (hr : y ≤ 2/7) :
    Side beta y 7 18 2 5 ∧ Side (-beta) (-y) 11 29 (-3) (-8) := by
  constructor <;> constructor <;> norm_num [beta,gold,abs_le] <;>
    first | constructor <;> linarith [root_bounds.1,root_bounds.2,sqrt5sq] |
            linarith [root_bounds.1,root_bounds.2,sqrt5sq]

theorem beta_only (y : ℝ) (G : Guard y) (hl : 3/11 ≤ y) (hr : y ≤ 2/7) : y = beta := by
  obtain ⟨a,b⟩ := beta_sides y hl hr
  exact (squeeze_side G a).antisymm (neg_le_neg_iff.mp (squeeze_side (flip G) b))

theorem gamma_sides (y : ℝ) (hl : 5/12 ≤ y) (hr : y ≤ 8/19) :
    Side gamma y 19 50 8 21 ∧ Side (-gamma) (-y) 12 31 (-5) (-13) := by
  constructor <;> constructor <;> norm_num [gamma,gold,abs_le] <;>
    first | constructor <;> linarith [root_bounds.1,root_bounds.2,sqrt5sq] |
            linarith [root_bounds.1,root_bounds.2,sqrt5sq]

theorem gamma_only (y : ℝ) (G : Guard y) (hl : 5/12 ≤ y) (hr : y ≤ 8/19) : y = gamma := by
  obtain ⟨a,b⟩ := gamma_sides y hl hr
  exact (squeeze_side G a).antisymm (neg_le_neg_iff.mp (squeeze_side (flip G) b))
end GoldenMobius