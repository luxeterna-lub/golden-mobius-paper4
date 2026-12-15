module
public import GoldenMobius.Cubic.Orbit
@[expose] public section
noncomputable section
namespace GoldenMobius
open Real Finset
open Filter Topology

def scaled (x y : ℝ) (n : ℕ) := √n * err x y n
def best (t : ℝ) := 1/√(8*t^2+7*t-4)

def coordF (z w : ℂ) := w.im/(z^2).im
def coordE (z w : ℂ) := w.re-coordF z w*(z^2).re

theorem coords {t : ℝ} {z : ℂ} {u : Circle} (o : UnitOrbit t z u) (n : ℕ) :
    ep t n = (√t)^n*coordE z ((u:ℂ)^n) ∧ fp t n = (√t)^n*coordF z ((u:ℂ)^n) := by
  have hc := cpx_coord o n
  rw [← Complex.ofReal_pow,Complex.ext_iff] at hc
  simp only [Complex.add_im,Complex.add_re,Complex.ofReal_im,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_re,zero_add,zero_mul,add_zero,sub_zero] at hc
  have hf : fp t n = (√t)^n*coordF z ((u:ℂ)^n) := by
    rw [coordF,← mul_div_assoc,eq_div_iff o.im]
    exact hc.2
  refine ⟨?_,hf⟩
  unfold coordE
  linarith only [hc.1,congrArg (fun a => a*(z^2).re) hf]

theorem target {t : ℝ} (h : Plastic t) {z : ℂ} {u : Circle} (o : UnitOrbit t z u) :
    ∃ w : Circle, coordE z w = 1/√(K t) ∧ coordF z w = 1/√(K t) := by
  have hn : ‖1+z^2‖ = √(K t) := by rw [← o.size,sqrt_sq (norm_nonneg _)]
  have hp := K_pos h
  let w : Circle := ⟨((1/√(K t):ℝ):ℂ)*(1+z^2),mem_sphere_zero_iff_norm.2 (by
    rw [norm_mul,hn,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    field_simp)⟩
  have hw : (w:ℂ) = ((1/√(K t):ℝ):ℂ)*(1+z^2) := rfl
  have hf : coordF z w = 1/√(K t) := by
    rw [coordF,hw]
    simp only [Complex.mul_im,Complex.add_im,Complex.ofReal_im,Complex.ofReal_re,
      Complex.one_im,zero_add,zero_mul,add_zero,mul_div_cancel_right₀ _ o.im]
  refine ⟨w,?_,hf⟩
  rw [coordE,hf,hw]
  simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_im,Complex.ofReal_re,
    Complex.one_re,zero_mul,sub_zero]
  ring

theorem approximate {t : ℝ} (h : Plastic t) :
    ∃ m : ℕ → ℕ, ∃ a : ℕ → ℝ, Tendsto m atTop atTop ∧
      Tendsto a atTop (𝓝 (best t)) ∧ ∀ i, scaled t (t^2) (m i) ≤ a i := by
  obtain ⟨z,u,o⟩ := orbit_exists h
  obtain ⟨w,we,wf⟩ := target h o
  obtain ⟨k,hk,hw⟩ := directions (nonreal h o) w
  have hp : 0 < t := by linarith [(plastic_bounds h).1]
  have hu : t < 1 := by linarith [(plastic_bounds h).2]
  have hd : 0 < D t := by linarith [(constants h).1]
  have hK := K_pos h
  let m (i : ℕ) := (vec (k i)).m
  let a (i : ℕ) := coordE z ((u:ℂ)^k i)
  let b (i : ℕ) := coordF z ((u:ℂ)^k i)
  let r (i : ℕ) := (√t)^k i
  have ha : Tendsto a atTop (𝓝 (1/√(K t))) := by
    rw [← we]
    exact (show Continuous (coordE z) by unfold coordE coordF;fun_prop).continuousAt.tendsto.comp hw
  have hb : Tendsto b atTop (𝓝 (1/√(K t))) := by
    rw [← wf]
    exact (show Continuous (coordF z) by unfold coordF;fun_prop).continuousAt.tendsto.comp hw
  have hr : Tendsto r atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sqrt_nonneg t) (by
      nlinarith [sq_sqrt hp.le] : √t < 1)).comp hk
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ hp |>.mpr hu)).comp hk
  have ez : Tendsto (fun i => ep t (k i)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hr.mul ha).congr (fun i => (coords o (k i)).1.symm)
  have fz : Tendsto (fun i => fp t (k i)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hr.mul hb).congr (fun i => (coords o (k i)).2.symm)
  have hz := (ez.add (fz.const_mul (t^2))).neg
  have hm : Tendsto m atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine ((ht.atTop_add hz).atTop_div_const hd).congr ?_
    intro i
    change ((t⁻¹)^k i+ -(_+_))/D t = (m i:ℝ)
    rw [div_eq_iff hd.ne']
    unfold m
    linarith [real_coord h (k i)]
  have hmr : Tendsto (fun i => (m i:ℝ)*r i^2) atTop (𝓝 (1/D t)) := by
    have hh := ((hz.mul (hr.pow 2)).const_add 1).div_const (D t)
    simp only [mul_zero,add_zero,neg_zero,zero_mul] at hh
    refine hh.congr ?_
    intro i
    have hh' : (t⁻¹)^k i*r i^2 = 1 := by
      unfold r
      rw [← pow_mul,mul_comm (k i),pow_mul,sq_sqrt hp.le,← mul_pow,inv_mul_cancel₀ hp.ne',one_pow]
    rw [div_eq_iff hd.ne']
    unfold m
    linarith only [hh',congrArg (fun x => x*r i^2) (real_coord h (k i))]
  refine ⟨m,fun i => √((m i:ℝ)*r i^2)*max |a i| |b i|,hm,?_,?_⟩
  · have hc := hmr.sqrt.mul (ha.abs.max hb.abs)
    rw [max_self,abs_of_pos (by positivity),sqrt_div (by norm_num),sqrt_one,
      div_mul_div_comm,one_mul,← sqrt_mul hd.le,dk h] at hc
    exact hc
  intro i
  have rp : 0 ≤ r i := by unfold r;positivity
  dsimp only [scaled]
  rw [sqrt_mul (by positivity),sqrt_sq rp,mul_assoc,mul_max_of_nonneg _ _ rp]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  have A : near (m i*t) ≤ |ep t (k i)| := by
    unfold ep
    rw [abs_sub_comm]
    simpa only [Int.cast_natCast] using near_le (m i*t) ((vec (k i)).p:ℤ)
  have B : near (m i*t^2) ≤ |fp t (k i)| := by
    unfold fp
    rw [abs_sub_comm]
    simpa only [Int.cast_natCast] using near_le (m i*t^2) ((vec (k i)).q:ℤ)
  rw [(coords o (k i)).1,abs_mul,abs_of_nonneg rp] at A
  rw [(coords o (k i)).2,abs_mul,abs_of_nonneg rp] at B
  exact max_le_max A B

theorem main_B {t : ℝ} (h : Plastic t) :
    infPos (scaled t (t^2)) = best t ∧ liminf (scaled t (t^2)) atTop = best t := by
  obtain ⟨m,a,hm,ha,hb⟩ := approximate h
  have upper (c : ℝ) (hc : ∀ᶠ n in atTop, c ≤ scaled t (t^2) n) : c ≤ best t :=
    ge_of_tendsto ha ((hm.eventually hc).mono fun i hi => hi.trans (hb i))
  have hl : ∀ᶠ n in atTop, best t ≤ scaled t (t^2) n :=
    (eventually_ge_atTop 1).mono fun n hn => (strict_all h n hn).le
  have hz : ∀ n, 0 < n → 0 ≤ scaled t (t^2) n := fun n _ =>
    mul_nonneg (sqrt_nonneg _) ((near_nn _).trans (le_max_left _ _))
  have hco : IsCoboundedUnder (· ≥ ·) atTop (scaled t (t^2)) := by
    refine ⟨best t,fun c hc => upper c hc⟩
  constructor
  · exact le_antisymm (upper _ ((eventually_ge_atTop 1).mono
      fun n hn => (infPos_spec hz _).mp le_rfl n hn))
      ((infPos_spec hz _).mpr fun n hn => (strict_all h n hn).le)
  exact le_antisymm (liminf_le_of_le (isBoundedUnder_of_eventually_ge hl) upper)
    (le_liminf_of_le hco hl)

theorem reversed_B {t : ℝ} (h : Plastic t) :
    infPos (scaled (1-t) (1-t^2)) = best t ∧
    liminf (scaled (1-t) (1-t^2)) atTop = best t ∧
    ∀ n, 0 < n → best t < scaled (1-t) (1-t^2) n := by
  have eq : scaled (1-t) (1-t^2) = scaled t (t^2) := by funext i;rw [scaled,err_flip,scaled]
  rw [eq]
  exact ⟨(main_B h).1,(main_B h).2,strict_all h⟩
end GoldenMobius