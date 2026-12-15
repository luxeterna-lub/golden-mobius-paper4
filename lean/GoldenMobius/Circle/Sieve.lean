module
public import GoldenMobius.Circle.Tail
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset
theorem sieve23 (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1/2)
    (guard : ∀ q : ℕ, 0 < q → q ≤ 23 → 4/9 ≤ (q+1:ℝ)*near (q*x)) :
    (82/297 ≤ x ∧ x ≤ 851/3078) ∨ (407/1377 ≤ x ∧ x ≤ 293/990) ∨
    (794/2079 ≤ x ∧ x ≤ 313/819) ∨ (589/1404 ≤ x ∧ x ≤ 359/855) := by
  have gap (q : ℕ) (p : ℤ) (hq : 0 < q) (hu : q ≤ 23) :
      4/9 ≤ (q+1:ℝ)*(q*x-p) ∨ 4/9 ≤ (q+1:ℝ)*(p-q*x) := by
    have h := (guard q hq hu).trans (mul_le_mul_of_nonneg_left (near_le _ p) (by positivity))
    rcases le_total 0 (q*x-p) with ha|ha
    · rw [abs_of_nonneg ha] at h
      exact Or.inl h
    rw [abs_of_nonpos ha, neg_sub] at h
    exact Or.inr h
  have g0 := gap 1 0 (by decide) (by decide)
  norm_num at g0
  have h0 := g0.resolve_right (by linarith only [lo])
  have g1 := gap 9 2 (by decide) (by decide)
  norm_num at g1
  have h1 := g1.resolve_right (by linarith only [h0])
  have g2 := gap 22 5 (by decide) (by decide)
  norm_num at g2
  have h2 := g2.resolve_right (by linarith only [h1])
  have g3 := gap 4 1 (by decide) (by decide)
  norm_num at g3
  have h3 := g3.resolve_right (by linarith only [h2])
  have g4 := gap 11 3 (by decide) (by decide)
  norm_num at g4
  have h4 := g4.resolve_right (by linarith only [h3])
  by_cases H5 : x ≤ 851/3078
  · exact Or.inl ⟨by linarith only [h4],H5⟩
  have g5 := gap 18 5 (by decide) (by decide)
  norm_num at g5
  have h5 := g5.resolve_right (by linarith only [H5])
  have g6 := gap 7 2 (by decide) (by decide)
  norm_num at g6
  have h6 := g6.resolve_right (by linarith only [h5])
  have g7 := gap 17 5 (by decide) (by decide)
  norm_num at g7
  have h7 := g7.resolve_right (by linarith only [h6])
  by_cases H8 : x ≤ 293/990
  · exact Or.inr (Or.inl ⟨by linarith only [h7],H8⟩)
  have g8 := gap 10 3 (by decide) (by decide)
  norm_num at g8
  have h8 := g8.resolve_right (by linarith only [H8])
  have g9 := gap 3 1 (by decide) (by decide)
  norm_num at g9
  have h9 := g9.resolve_right (by linarith only [h8])
  have g10 := gap 8 3 (by decide) (by decide)
  norm_num at g10
  have h10 := g10.resolve_right (by linarith only [h9])
  have g11 := gap 21 8 (by decide) (by decide)
  norm_num at g11
  have h11 := g11.resolve_right (by linarith only [h10])
  by_cases H12 : x ≤ 313/819
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [h11],H12⟩))
  have g12 := gap 13 5 (by decide) (by decide)
  norm_num at g12
  have h12 := g12.resolve_right (by linarith only [H12])
  have g13 := gap 5 2 (by decide) (by decide)
  norm_num at g13
  have h13 := g13.resolve_right (by linarith only [h12])
  have g14 := gap 12 5 (by decide) (by decide)
  norm_num at g14
  have h14 := g14.resolve_right (by linarith only [h13])
  by_cases H15 : x ≤ 359/855
  · exact Or.inr (Or.inr (Or.inr (⟨by linarith only [h14],H15⟩)))
  have g15 := gap 19 8 (by decide) (by decide)
  norm_num at g15
  have h15 := g15.resolve_right (by linarith only [H15])
  have g16 := gap 7 3 (by decide) (by decide)
  norm_num at g16
  have h16 := g16.resolve_right (by linarith only [h15])
  have g17 := gap 2 1 (by decide) (by decide)
  norm_num at g17
  have h17 := g17.resolve_right (by linarith only [h16])
  linarith only [hi,h17]
end GoldenMobius