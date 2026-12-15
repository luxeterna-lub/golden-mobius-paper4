module
public import GoldenMobius.Cubic.Norm
@[expose] public section
namespace GoldenMobius.RC1

theorem square_gap (t : ℝ) (h : t^3+t^2-1 = 0) :
    (1+t)*(2*t+t^4) - (3+t-t^2) = (t-t^2)^2 := by
  linear_combination (t^2-t+3)*h

theorem gap_alt (t : ℝ) (h : t^3+t^2-1 = 0) :
    (1+t)*(2*t+t^4) - (3+t-t^2) = 4*t^2+t-3 := by
  linear_combination t^2*h

theorem linear_nonzero (n : ℕ) (hn : 0 < n) (p q : ℤ) (t : ℝ)
    (ht : t^3+t^2-1 = 0) :
    (n:ℝ)*t + p + q*t^2 ≠ 0 := by
  have hc : cubic (n:ℝ) (p:ℝ) (q:ℝ) ≠ 0 := by
    have hw := norm_ne n hn p q
    unfold cubic at hw ⊢
    exact_mod_cast hw
  rw [factor _ _ _ _ ht] at hc
  exact left_ne_zero_of_mul hc

theorem Y_nonzero (n : ℕ) (hn : 0 < n) (p q : ℤ) (t : ℝ)
    (ht : t^3+t^2-1 = 0) :
    ((n:ℝ)*t+p+q*t^2)^2 * ((p:ℝ)-q-n*(t-t^2)) ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ (linear_nonzero n hn p q t ht))
  have hh := linear_nonzero n hn (q-p) (-(n:ℤ)) t ht
  push_cast at hh
  intro hz
  apply hh
  linarith

-- A deliberately loose rational cutoff suffices. U is the magnitude of the
-- main contribution, V bounds the triangle sum after the remainder.
theorem short_cutoff (t D K U V : ℝ) (hd : 0 < D) (hd2 : D < 2)
    (ht : 3/4 < t) (ht' : t < 19/25)
    (hgap : (1+t)*D - K = (t-t^2)^2)
    (hu : U^2*D ≤ K) (hu0 : 0 ≤ U) (hv0 : 0 ≤ V)
    (hv : V ≤ U + 11/100000000) : V^2 < 1+t := by
  have ha : 17/100 < t-t^2 := by
    nlinarith [mul_pos (show 0 < t by linarith) (sub_pos.mpr ht')]
  have hsq : 1/50 < (t-t^2)^2 := by nlinarith
  have gap : U^2 < 1+t-1/100 := by
    apply lt_of_mul_lt_mul_right _ hd.le
    linarith
  have u2 : U < 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ U + 11/100000000 + V by linarith)]

end GoldenMobius.RC1
