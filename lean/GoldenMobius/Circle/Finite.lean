module
public import GoldenMobius.Basic
public section
noncomputable section
namespace GoldenMobius
open Real Finset
theorem delta_bound {N : ℕ} (h : 2 ≤ N) (x : ℝ) : delta N x ≤ 1/(N:ℝ) := by
  obtain ⟨k,hk,hu,he⟩ := Real.exists_nat_abs_mul_sub_round_le x (show 0 < N-1 by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_add_cancel] at he
  exact ((least_spec h (fun i => near (i*x))).2 k hk (by omega)).trans he

@[expose] def Safe (N : ℕ) (x : ℝ) := ∀ m : ℕ, 1 ≤ m → m < N → 1/(N:ℝ) ≤ near (m*x)
theorem last_cell {N : ℕ} (h : 2 ≤ N) (x : ℝ) (hs : Safe N x) :
    Int.fract (N*x) < 1/(N:ℝ) := by
  have hn : 0 < N := by omega
  have hc : (Ico (0:ℤ) ↑N).card < (range (N+1)).card := by simp
  obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun i : ℕ => cell N (i*x)) (fun i _ => cell_mem hn _)
  rw [mem_range] at hi hj
  wlog lt : j < i generalizing i j
  · exact this j hj i hi ne.symm eq.symm (by omega)
  have close := cell_close hn eq
  rw [← sub_mul, ← Nat.cast_sub lt.le] at close
  have : i-j ≥ N := by exact le_of_not_gt fun hh => (hs (i-j) (by omega) hh).not_gt close
  have hiN : i = N := by omega
  have hj0 : j = 0 := by omega
  subst i j
  simp [cell] at eq
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < N)]
  exact eq.2

theorem collision {N : ℕ} (h : 2 ≤ N) (x : ℝ) (hs : Safe N x) :
    Int.fract (N*x) = 0 := by
  by_contra he
  have a := last_cell h x hs
  have b := last_cell h (-x) (by
    intro m hm hn
    rw [mul_neg,near_neg]
    exact hs m hm hn)
  rw [mul_neg,Int.fract_neg he] at b
  have hn : (2:ℝ) ≤ N := by exact_mod_cast h
  have : 1/(N:ℝ) ≤ 1/2 := by gcongr
  linarith

theorem safe_iff {N : ℕ} (h : 2 ≤ N) (x : ℝ) :
    Safe N x ↔ ∃ p : ℕ, p.Coprime N ∧ Int.fract x = (p:ℝ)/N := by
  have hn : 0 < N := by omega
  have hr : (0:ℝ) < N := by exact_mod_cast hn
  have red (m : ℕ) : near (m*Int.fract x) = near (m*x) := by
    rw [show (m:ℝ)*Int.fract x = m*x-((↑m*⌊x⌋:ℤ):ℝ) by unfold Int.fract; push_cast; ring,near_sub]
  constructor
  · intro hs
    let p := ⌊(N:ℝ)*Int.fract x⌋₊
    have hp : (p:ℝ) = N*Int.fract x := by
      have hh : Int.fract (N*Int.fract x) = 0 := by
        rw [show (N:ℝ)*Int.fract x = N*x-((↑N*⌊x⌋:ℤ):ℝ) by unfold Int.fract; push_cast; ring,
          Int.fract_sub_intCast, collision h x hs]
      rw [Int.fract,sub_eq_zero] at hh
      unfold p
      rw [natCast_floor_eq_intCast_floor (mul_nonneg hr.le (Int.fract_nonneg _))]
      exact hh.symm
    refine ⟨p,?_,(eq_div_iff hr.ne').mpr (by rw [mul_comm,hp])⟩
    let d := p.gcd N
    have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hn
    obtain ⟨a,ha⟩ : d ∣ p := Nat.gcd_dvd_left _ _
    obtain ⟨b,hb⟩ : d ∣ N := Nat.gcd_dvd_right _ _
    change d = 1
    by_contra he
    have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hb; omega)
    have hb1 : b < N := by nlinarith [show 2 ≤ d by omega]
    have hx : (b:ℝ)*Int.fract x = a := by
      rw [ha,hb] at hp
      push_cast at hp
      apply mul_left_cancel₀ (by positivity : (d:ℝ) ≠ 0)
      rw [← mul_assoc,hp]
    have hu := hs b hb0 hb1
    rw [← red,hx,near, round_natCast] at hu
    simp at hu
    omega
  · rintro ⟨p,hp,hx⟩ m hm hu
    rw [← red,hx,← mul_div_assoc,← Nat.cast_mul,near,abs_sub_round_div_natCast_eq]
    have ne : m*p % N ≠ 0 := fun e =>
      (Nat.not_dvd_of_pos_of_lt hm hu) (hp.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero e))
    have hh := Nat.mod_lt (m*p) hn
    apply div_le_div_of_nonneg_right _ hr.le
    exact_mod_cast (show 1 ≤ min (m*p % N) (N - m*p % N) by omega)

theorem finite_optimum {N : ℕ} (h : 2 ≤ N) (x : ℝ) :
    delta N x ≤ 1/(N:ℝ) ∧
    (delta N x = 1/(N:ℝ) ↔ ∃ p : ℕ, p.Coprime N ∧ Int.fract x = (p:ℝ)/N) ∧
    (N * chord (delta N x) ≤ N * chord (1/(N:ℝ))) ∧
    (N * chord (delta N x) = N * chord (1/(N:ℝ)) ↔ delta N x = 1/(N:ℝ)) ∧
    (delta N x = 1/(N:ℝ) → delta (N+1) x = 0) := by
  have hd := delta_bound h x
  have hn : (2:ℝ) ≤ N := by exact_mod_cast h
  have hp : (0:ℝ) < N := by linarith
  have hh : 1/(N:ℝ) ≤ 1/2 := by gcongr
  obtain ⟨⟨m,hm,he⟩,hl⟩ := least_spec h (fun i => near (i*x))
  have hz : 0 ≤ delta N x := by rw [delta,he]; exact near_nn _
  have eq : delta N x = 1/(N:ℝ) ↔ Safe N x :=
    ⟨fun e i a b => e ▸ hl i a b,fun s => hd.antisymm (by rw [delta,he]; exact s m hm.1 hm.2)⟩
  refine ⟨hd,eq.trans (safe_iff h x),mul_le_mul_of_nonneg_left (chord_mono hz hh hd) hp.le,
    ⟨fun e => hd.eq_or_lt.resolve_right fun lt => (mul_lt_mul_of_pos_left
      (chord_strict hz hh lt) hp).ne e,fun e => by rw [e]⟩,?_⟩
  intro e
  obtain ⟨⟨k,_,hk⟩,hh'⟩ := least_spec (show 2 ≤ N+1 by omega) (fun i => near (i*x))
  unfold delta
  refine le_antisymm ((hh' N (by omega) (by omega)).trans ?_) (by rw [hk]; exact near_nn _)
  rw [near,abs_sub_round_eq_min,collision h x (eq.mp e)]
  exact min_le_left _ _
end GoldenMobius