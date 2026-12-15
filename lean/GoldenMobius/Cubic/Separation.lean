module
public import GoldenMobius.Circle.Prasad
public import GoldenMobius.Circle.Finite
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset

structure Plastic (t : ℝ) : Prop where
  eq : t^3 + t^2 - 1 = 0
  lo : 0 ≤ t
  hi : t ≤ 1

def D (t : ℝ) := 2*t+t^4
def K (t : ℝ) := 3+t-t^2
def safeC (t : ℝ) := 1/√((D t+(1+t^2)/2)*K t)
def err (x y : ℝ) (m : ℕ) := max (near (m*x)) (near (m*y))
theorem err_flip (x y : ℝ) (m : ℕ) : err (1-x) (1-y) m = err x y m := by
  rw [err,reflected,reflected,err]

theorem plastic_bounds {t : ℝ} (h : Plastic t) :
    754877666/1000000000 < t ∧ t < 754877667/1000000000 := by
  have z := h.lo
  constructor
  · by_contra! H
    nlinarith [h.eq,pow_le_pow_left₀ z H 3]
  · by_contra! H
    nlinarith [h.eq,pow_le_pow_left₀ (by norm_num) H 3]

theorem plastic_exists : ∃ t, Plastic t := by
  obtain ⟨t,ht,h⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    (f := fun x : ℝ => x^3+x^2-1) (by fun_prop) (show (0:ℝ) ∈ Set.Icc _ _ from
      ⟨by norm_num,by norm_num⟩)
  exact ⟨t,h,ht.1,ht.2⟩

theorem K_pos {t : ℝ} (h : Plastic t) : 0 < K t := by
  unfold K; nlinarith [h.lo,h.hi]
theorem safe_pos {t : ℝ} (h : Plastic t) : 0 < safeC t := by
  have := K_pos h
  have := h.lo
  unfold safeC D
  positivity

theorem separation {t : ℝ} (h : Plastic t) (m : ℕ) (hm : 0 < m) :
    safeC t/√m ≤ err t (t^2) m := by
  let E := err t (t^2) m
  have hn : 0 ≤ E := (near_nn _).trans (le_max_left _ _)
  have hu : E ≤ 1/2 := max_le (near_half _) (near_half _)
  have hb := bound_all m hm (round (m*t)) (round (m*t^2)) t E h.eq h.lo h.hi
    (by rw [abs_sub_comm]; exact le_max_left _ _) (by rw [abs_sub_comm]; exact le_max_right _ _) hu
  have hx : 0 < (D t+(1+t^2)/2)*K t := by
    have := K_pos h
    have := h.lo
    unfold D
    positivity
  have H : 1 ≤ (m:ℝ)*((D t+(1+t^2)/2)*K t)*E^2 := by
    unfold D K; linarith
  have a := Real.sqrt_le_sqrt H
  rw [sqrt_one,sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_sq hn] at a
  rw [safeC,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  change 1 ≤ E*√m*_
  linarith

theorem pigeon_pair {N M : ℕ} (hm : 0 < M) (hc : M^2 < N) (x y : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ m < N ∧ err x y m < 1/(M:ℝ) := by
  let I := Ico (0:ℤ) M
  have h : (I ×ˢ I).card < (range N).card := by simpa [I,sq] using hc
  obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to h
    (f := fun i : ℕ => (cell M (i*x),cell M (i*y))) (fun i _ =>
      mem_product.mpr ⟨cell_mem hm _,cell_mem hm _⟩)
  rw [mem_range] at hi hj
  wlog lt : j < i generalizing i j
  · exact this j hj i hi ne.symm eq.symm (by omega)
  refine ⟨i-j,by omega,by omega,?_⟩
  rw [err,Nat.cast_sub lt.le,sub_mul,sub_mul]
  exact max_lt (cell_close hm (congrArg Prod.fst eq)) (cell_close hm (congrArg Prod.snd eq))

theorem coset (x y u v : ℝ) (a b k n : ℤ) (h : a*x+b*y = (n:ℝ)) :
    Int.fract (a*(u+k*x)+b*(v+k*y)) = Int.fract (a*u+b*v) := by
  rw [show a*(u+k*x)+b*(v+k*y) = (a*u+b*v)+((k*n:ℤ):ℝ) by
    push_cast; linear_combination (k:ℝ)*h,Int.fract_add_intCast]

theorem grid {M N : ℕ} (hm : 0 < M) :
    ((range N).image (fun i : ℕ => (cell M (i*gold),cell M (i*(1-gold))))).card ≤ M+1 := by
  let S := (Ico (0:ℤ) M).image (fun j => (j, (M:ℤ)-1-j))
  have sub : (range N).image (fun i : ℕ => (cell M (i*gold),cell M (i*(1-gold)))) ⊆
      insert (0,0) S := by
    intro z hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    by_cases hk : k = 0
    · simp [hk,cell]
    have hn : 0 < M*k := Nat.mul_pos hm (Nat.pos_of_ne_zero hk)
    have hd := gold_lower _ hn
    have ne : 0 < near ((M*k:ℕ)*gold) := pos_of_mul_pos_right (g_bounds.1.trans_le hd |>.trans'
      (by norm_num : (0:ℝ) < 19/50)) (by positivity)
    have nz : Int.fract (Int.fract (k*gold)*M) ≠ 0 := by
      rw [show Int.fract (k*gold)*M = (↑(M*k:ℕ):ℝ)*gold - ((⌊k*gold⌋*M:ℤ):ℝ) by
        unfold Int.fract; push_cast; ring,Int.fract_sub_intCast]
      intro E
      rw [near,abs_sub_round_eq_min,E] at ne
      exact (min_le_left _ _).not_gt ne
    have nf : Int.fract (k*gold) ≠ 0 := by intro e; simp [e] at nz
    have he : Int.fract (k*(1-gold)) = 1-Int.fract (k*gold) := by
      rw [show (k:ℝ)*(1-gold) = -(k*gold)+((k:ℤ):ℝ) by push_cast; ring,
        Int.fract_add_intCast,Int.fract_neg nf]
    apply mem_insert_of_mem
    refine mem_image.mpr ⟨cell M (k*gold),cell_mem hm _,Prod.ext rfl ?_⟩
    change (M:ℤ)-1-cell M (k*gold) = cell M (k*(1-gold))
    unfold cell
    rw [he]
    symm
    apply Int.floor_eq_iff.mpr
    have lo := Int.fract_nonneg (Int.fract (k*gold)*M)
    have hi := Int.fract_lt_one (Int.fract (k*gold)*M)
    have pos := lt_of_le_of_ne lo (Ne.symm nz)
    unfold Int.fract at hi pos
    push_cast
    unfold Int.fract
    constructor <;> linarith
  refine (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right ?_ _))
  exact card_image_le.trans (by simp)
end GoldenMobius