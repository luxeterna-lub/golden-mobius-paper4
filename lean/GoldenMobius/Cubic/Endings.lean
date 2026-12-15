module
public import GoldenMobius.Cubic.Embedding
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset

set_option maxHeartbeats 3500000 in
theorem box27 {t : ℝ} (h : Plastic t) (a b c : ℤ)
    (hr : |ev t (lift3 (a,b,c))| < 0.68)
    (hz : conj2 t (lift3 (a,b,c)) < 1.34^2) :
    a = 0 ∧ b = 0 ∧ (c = 0 ∨ c = 1 ∨ c = -1) := by
  obtain ⟨A,B,C⟩ := interpolation h a b c hr hz
  rw [abs_lt] at A B C
  have ha : -2 < a ∧ a < 2 := by exact_mod_cast A
  have hb : -2 < b ∧ b < 2 := by exact_mod_cast B
  have hc : -2 < c ∧ c < 2 := by exact_mod_cast C
  obtain ⟨l,u⟩ := plastic_bounds h
  have L : 0.569 < t^2 := by nlinarith
  have U : t^2 < 0.571 := by nlinarith
  obtain ⟨a1,a2⟩ := ha
  obtain ⟨b1,b2⟩ := hb
  obtain ⟨c1,c2⟩ := hc
  clear A B C
  rw [abs_lt] at hr
  obtain ⟨x,y⟩ := hr
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num [ev,conj2,lift3] at * <;> linarith

theorem ending_square {t : ℝ} (h : Plastic t) (v : Coefs ℤ)
    (hr : |ev t (lift3 v)| < 0.68) (hz : conj2 t (lift3 v) < 1+t) :
    ev t (lift3 v) = 0 := by
  rcases v with ⟨a,b,c⟩
  obtain ⟨l,u⟩ := plastic_bounds h
  obtain ⟨rfl,rfl,hc⟩ := box27 h a b c hr (by linarith)
  rcases hc with rfl|rfl|rfl <;> norm_num [ev,lift3,conj2] at *

theorem ending_mod3 {t : ℝ} (h : Plastic t) (v : Coefs ℤ)
    (hr : |ev t (lift3 v)| < 0.68) (hz : conj2 t (lift3 v) < 1.34^2)
    (hm : lift3 (R := ZMod 3) v ≠ (0,0,1) ∧ lift3 (R := ZMod 3) v ≠ (0,0,-1)) :
    ev t (lift3 v) = 0 := by
  rcases v with ⟨a,b,c⟩
  obtain ⟨rfl,rfl,hc⟩ := box27 h a b c hr hz
  rcases hc with rfl|rfl|rfl
  · simp [ev,lift3]
  · exact False.elim (hm.1 (by simp [lift3]))
  exact False.elim (hm.2 (by simp [lift3]))
end GoldenMobius