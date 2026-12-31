module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Progress
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Ray comparison for the ordinary estimate

Convert the smoothed sweep inequality to a differential inequality for
the sweep second moment. Its derivative comes from the part of the
velocity proportional to price. Bootstrap with a weak velocity so
initial errors die out; finish with a sharp velocity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {G : Game E n}

namespace Sweep

def energy (s : Sweep G) (x : E) := ∑ i, s.cost i x 0 0

theorem energy_pos (s : Sweep G) (x : E) : 0 ≤ s.energy x :=
  Finset.sum_nonneg fun _ _ => s.cost_pos ..

@[fun_prop]
theorem energy_cont (s : Sweep G) : Continuous s.energy := by unfold energy; fun_prop

end Sweep

structure Drive (G : Game E n) where
  x : E
  k : ℝ
  L : ℝ
  hk : 0 < k
  hL : 0 < L
  v : Fin n → E
  a : Price n

namespace Drive
variable (d : Drive G) (s : Sweep G) (m : Mist (E × ℝ))

def plan (t : ℝ) (ht : 0 < t) : Plan E n where
  g := 0
  a := d.a
  u i := t • d.v i
  w := (d.k / t) • d.x
  lam := d.L / t^2
  hlam := div_pos d.hL (pow_pos ht _)
  T := 0
  hT := le_rfl

def coeff := 2*d.k^2*G.D d.x + d.L

def reward (i : Fin n) (bal der : ℝ) :=
  (d.a i + d.k*G.D.cross (d.v i) d.x)*bal +
  G.D (d.v i)*G.m i + G.budget i (d.a i)/d.L - der

def income (t : ℝ) (i : Fin n) :=
  d.reward i
    (m.blur (t • d.x) (fun y => s.bal i y 0) / t^2)
    (m.partialX (t • d.x) (d.v i) (fun y => s.bal i y 0) / t)

def force (t : ℝ) :=
  (∑ i, d.income s m t i) - m.blur (t • d.x) G.e / t^2

def target := (∑ i, d.reward i (G.Y i d.x) ((G.Y i).cross d.x (d.v i))) - G.e d.x

def H (t : ℝ) := m.blur (t • d.x) s.energy

def rate (t : ℝ) := m.partialX (t • d.x) d.x s.energy

lemma derivative (t) : HasDerivAt (d.H s m) (d.rate s m t) t := by
  unfold H rate
  simpa only [zero_add] using m.deriv_blur s.energy s.energy_cont 0 d.x t

lemma ode (hM : G.M = 0) {t : ℝ} (ht : 0 < t) :
    d.k*t*d.rate s m t ≤ d.coeff*d.H s m t + t^4*d.force s m t := by
  let p := d.plan t ht
  let y := t • d.x
  have q (i) : m.blur y (s.quoteAt p i) -
      m.partialX y (p.u i) (fun z => s.bal i z (p.g i)) =
      d.coeff / t^2 * m.blur y (fun z => s.cost i z 0 0) + t^2 * d.income s m t i := by
    unfold Sweep.quoteAt
    simp only [p,plan, Pi.zero_apply, hM, zero_mul, sub_zero, add_zero, zero_add,
      Quad.scale,Quad.scale_left,Quad.scale_right, Abacus.add]
    simp only [Mist.blur_const,Abacus.mul,Mist.partial_scale]
    unfold income reward coeff y
    have := d.hL
    field_simp
    ring
  have a := s.moment p m y (fun _ => Or.inl hM)
  simp only [q] at a
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Abacus.sum, ← Abacus.sum] at a
  change _ ≤ d.coeff / t^2 * d.H s m t + t^2*(∑ i, d.income s m t i) -
    m.partialX y ((d.k/t) • d.x) s.energy at a
  rw [Mist.partial_scale] at a
  -- Normalize.
  change m.blur y G.e ≤ _ + _ - (d.k/t)*d.rate s m t at a
  field_simp at a
  unfold force
  field_simp
  dsimp only [y] at a
  linarith only [a]

/-- Weighted difference estimate. -/
private lemma compare_ode (q : ℕ) (hq : q = 1 ∨ q = 3)
    (a b k R : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f f' : ℝ → ℝ)
    (der : ∀ t, HasDerivAt f (f' t) t)
    (h : ∀ t ∈ Icc a b, k*t*f' t ≤ k*q*f t + t^4*R) :
    k*f b / b^q ≤ k*f a / a^q + R*((b^(4-q)-a^(4-q))/(4-q)) := by
  let g (t : ℝ) := k*f t / t^q - R*(t^(4-q)/(4-q))
  let v (t : ℝ) := (k*t*f' t - (k*q*f t + t^4*R)) / t^(q+1)
  have d (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt g (v t) t := by
    have ht0 := ha.trans_le ht.1
    have dt := hasDerivAt_id' t
    unfold g
    convert! (((der t).const_mul k).div (dt.pow q) (by dsimp; positivity)).sub
      (((dt.pow (4-q)).div_const (4-(q:ℝ))).const_mul R) using 1
    unfold v
    rcases hq with rfl|rfl <;> norm_num <;> field_simp <;> ring
  have e : g b ≤ g a := by
    rcases hab.eq_or_lt with rfl|hlt
    · exact le_rfl
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope g v hlt
      (fun _ ht => (d _ ht).continuousAt.continuousWithinAt)
      (fun _ ht => d _ (Ioo_subset_Icc_self ht))
    have hv : v t ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (h t (Ioo_subset_Icc_self ht))) (pow_nonneg (ha.trans ht.1).le _)
    rwa [e, div_le_iff₀ (sub_pos.mpr hlt), zero_mul, sub_nonpos] at hv
  unfold g at e
  rw [sub_div]
  linarith only [e]

lemma compare (hM : G.M = 0) (q : ℕ) (hq : q = 1 ∨ q = 3)
    (hc : d.coeff ≤ d.k*q) (a b R : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, d.force s m t ≤ R) :
    d.k*d.H s m b / b^q ≤ d.k*d.H s m a / a^q +
      R*((b^(4-q)-a^(4-q))/(4-q)) := by
  refine compare_ode q hq a b _ _ ha hab _ _ (d.derivative s m) fun t ht => ?_
  have h0 : 0 ≤ d.H s m t := by
    rw [H, ← m.blur_const (t • d.x) 0]
    exact m.blur_mono _ continuous_const s.energy_cont fun z _ => s.energy_pos z
  exact (d.ode s m hM (ha.trans_le ht.1)).trans
    (add_le_add (mul_le_mul_of_nonneg_right hc h0)
      (mul_le_mul_of_nonneg_left (h t ht) (by positivity)))

variable [FiniteDimensional ℝ E]

private lemma force_of {ι : Type*} {l : Filter ι} (s : ι → Sweep G)
    (m : ι → Mist (E × ℝ)) (hr : Tendsto (fun j => (m j).r) l (𝓝 0))
    (a b R) (ha : 0 < a) (hR : d.target < R)
    (hi : ∀ (t : ℝ), 0 < t → ∀ i,
      Tendsto (fun z : ι × ℝ => d.income (s z.1) (m z.1) z.2 i) (l ×ˢ 𝓝 t)
        (𝓝 (d.reward i (G.Y i d.x) ((G.Y i).cross d.x (d.v i))))) :
    ∀ᶠ j in l, ∀ t ∈ Icc a b, d.force (s j) (m j) t ≤ R := by
  apply on_compact isCompact_Icc
  intro t ht
  have ht0 := ha.trans_le ht.1
  have t' : Tendsto (@Prod.snd ι ℝ) (l ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
  have e := (Mist.tendsto_blur (μ := fun z => m z.1) (hr.comp (f := Prod.fst) tendsto_fst)
    (t'.smul (tendsto_const_nhds (x := d.x))) (f := G.e) (by fun_prop)).div
      (t'.pow 2) (by positivity)
  rw [G.e.scale,mul_div_cancel_left₀ _ (by positivity)] at e
  exact ((tendsto_finsetSum _ (fun i _ => hi t ht0 i)).sub e).eventually (ge_mem_nhds hR)

lemma eventually_force (a b R) (ha : 0 < a) (hR : d.target < R) :
    ∀ᶠ j in G.progress 0, ∀ t ∈ Icc a b, d.force j.s j.m t ≤ R := by
  refine d.force_of _ _ (G.prog_r 0) _ _ _ ha hR fun t ht i => ?_
  have t' : Tendsto Prod.snd (G.progress 0 ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
  have tx := t'.smul (tendsto_const_nhds (x := d.x))
  have a := (Game.blur_bal tendsto_fst tx i 0).div (t'.pow 2) (by positivity)
  have b := (Game.partial_bal tendsto_fst tx i 0 (d.v i)).div t' ht.ne'
  rw [mul_zero,sub_zero,Quad.scale,mul_div_cancel_left₀ _ (by positivity)] at a
  rw [Quad.scale_left,mul_div_cancel_left₀ _ ht.ne'] at b
  exact (((a.const_mul _).add_const _).add_const _).sub b

lemma quiet_compare (hM : G.M = 0) (hc : d.coeff ≤ d.k) (hv : d.v = 0) (hz : d.a = 0)
    (a b R : ℝ) (ha : 0 < a) (hab : a ≤ b) (hR : d.target < R) :
    d.k*s.energy (b • d.x)/b ≤ d.k*s.energy (a • d.x)/a + R*((b^3-a^3)/3) := by
  have ff : ∀ᶠ m in Mist.light E, ∀ t ∈ Icc a b, d.force s m t ≤ R := by
    refine d.force_of _ _ Mist.tendsto_light _ _ _ ha hR fun t _ i => ?_
    unfold income reward
    simp only [hv,hz, Pi.zero_apply,Mist.partial_zero, Quad.cross,
      map_zero,zero_apply,add_zero,mul_zero,zero_mul,zero_div]
    exact tendsto_const_nhds
  have h (t) : Tendsto (fun m => d.k*d.H s m t/t) (Mist.light E)
      (𝓝 (d.k*s.energy (t • d.x)/t)) :=
    ((Mist.tendsto_blur Mist.tendsto_light tendsto_const_nhds s.energy_cont).const_mul _).div_const _
  refine le_of_tendsto_of_tendsto (h b) ((h a).add_const _) (ff.mono fun m hm => ?_)
  have h := d.compare s m hM 1 (Or.inl rfl) (by simpa using hc) a b R ha hab hm
  norm_num at h
  exact h

end Drive

namespace Game

variable (G : Game E n)

/-- At the tiny initial time, energy/time tends to zero even under the
crude length-times-first-moment estimate. -/
private lemma seed {y : Stage G → E} {x} (hy : Tendsto y (G.progress 0) (𝓝 x)) :
    Tendsto (fun j => j.s.energy (((j.s.k)⁻¹)^2 • y j) / (((j.s.k)⁻¹)^2))
      (G.progress 0) (𝓝 0) := by
  let t (j : Stage G) := (j.s.k⁻¹)^2
  have hk := G.prog_k 0
  have hv : Tendsto t (G.progress 0) (𝓝 0) := by
    simpa only [show (0:ℝ)^2 = 0 by norm_num] using! hk.inv_tendsto_atTop.pow 2
  have ht := G.later_s_zero.comp (G.prog_s 0)
  change Tendsto (fun j : Stage G => j.s.s) _ _ at ht
  have ht' : Tendsto (fun j => j.s.k*t j) (G.progress 0) (𝓝 0) := by
    refine hk.inv_tendsto_atTop.congr' ?_
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with j hj
    unfold t; change j.s.k⁻¹ = _; field_simp
  have hr : Tendsto (fun j => j.s.rad (t j • y j)*t j) (G.progress 0) (𝓝 0) := by
    have a := (((((hv.smul hy).norm.pow 2).const_mul G.B).add ht).mul hv).add
      (ht'.const_mul (2*(n:ℝ)))
    rw [mul_zero, mul_zero, add_zero] at a
    exact a.congr fun j => by unfold Sweep.rad; ring
  obtain ⟨f,cf,b⟩ := G.tail_scale
  have h := hr.mul (cf.continuousAt.tendsto.comp hy)
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun j => div_nonneg (j.s.energy_pos _) (sq_nonneg _)) ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0),
    (G.prog_s 0).eventually G.later_plain] with j hj hstep
  have hp : 0 < t j := pow_pos (inv_pos.mpr hj) _
  refine (div_le_iff₀ hp).mpr ((j.s.cost_crude _).trans ?_)
  change j.s.rad _ * G.tail (t j • y j) (-j.s.s) ≤
    j.s.rad (t j • y j) * t j * f (y j) * t j
  rw [show j.s.s = t j ^ 2 from hstep]
  exact (mul_le_mul_of_nonneg_left (b _ _) (j.s.rad_nonneg _)).trans_eq (by ring)

variable [FiniteDimensional ℝ E]

private lemma startup (hM : G.M = 0) (x : E) :
    ∃ C : ℝ, ∀ b : ℝ, 0 < b → ∀ᶠ j in G.progress 0,
      j.m.blur (b • x) j.s.energy ≤ C*b^4 := by
  -- Arrange indicial coefficient at most 1.
  obtain ⟨k,hk,hk'⟩ : ∃ k : ℝ, 0 < k ∧ 2*k*G.D x < 1/2 := by
    have e : ∀ᶠ k in 𝓝 (0:ℝ), 2*k*G.D x < 1/2 :=
      (show Continuous (fun k => 2*k*G.D x) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by norm_num))
    have hp : ∀ᶠ k in 𝓝[>] (0:ℝ), 0 < k := self_mem_nhdsWithin
    exact (hp.and
      (e.filter_mono nhdsWithin_le_nhds)).exists
  let d (z) : Drive G := ⟨z,k,k/2,hk,by positivity,0,0⟩
  have cd : Continuous (fun z => (d z).target) := by
    simp only [Drive.target,d,Drive.reward]
    fun_prop
  obtain ⟨R,hR,Rpos⟩ := ((eventually_gt_atTop ((d x).target)).and (eventually_gt_atTop 0)).exists
  refine ⟨(1+R)/k, fun b hb => ?_⟩
  obtain ⟨w,hw,e⟩ := Mist.nearby (G.prog_r 0) (tendsto_const_nhds (x := b • x))
    (fun j => j.s.energy_cont)
  let y j := b⁻¹ • w j
  have hy : Tendsto y (G.progress 0) (𝓝 x) := by
    have v := (tendsto_const_nhds (x := b⁻¹)).smul hw
    rwa [inv_smul_smul₀ hb.ne'] at v
  have from0 := (G.seed hy).const_mul k
  rw [mul_zero] at from0
  have ka := ((G.prog_k 0).inv_tendsto_atTop.pow 2)
  rw [show (0:ℝ)^2 = 0 by norm_num] at ka
  filter_upwards [(cd.continuousAt.tendsto.comp hy).eventually (gt_mem_nhds hR),
    ((((G.D.cont continuous_id).continuousAt.tendsto).comp hy).const_mul (2*k)).eventually
      (gt_mem_nhds hk'), from0.eventually (ge_mem_nhds (pow_pos hb 3)),
    (G.prog_k 0).eventually (eventually_gt_atTop 0), ka.eventually (ge_mem_nhds hb)]
    with j hj hx hv kp hkb
  change 2*k*G.D (y j) < 1/2 at hx
  let a := (j.s.k⁻¹)^2
  have ha : 0 < a := pow_pos (inv_pos.mpr kp) _
  have hc : (d (y j)).coeff ≤ k := by
    change 2*k^2*G.D (y j)+k/2 ≤ k
    linarith only [mul_le_mul_of_nonneg_left hx.le hk.le]
  have hyj : k*j.s.energy (b • y j) / b ≤ (1+R)*b^3 := by
    refine ((d (y j)).quiet_compare j.s hM hc rfl rfl a b R ha hkb hj).trans ?_
    rw [add_mul,one_mul]
    exact add_le_add (by rw [mul_div_assoc]; exact hv)
      (mul_le_mul_of_nonneg_left (by linarith only [pow_pos hb 3,pow_pos ha 3]) Rpos.le)
  rw [div_le_iff₀ hb, show b • y j = w j by exact smul_inv_smul₀ hb.ne' _] at hyj
  rw [e j, div_mul_eq_mul_div, le_div_iff₀' hk]
  exact hyj.trans_eq (by ring)

def half (x : E) (r : ℝ) := ∑ i, (G.H i x).half 0 r

private lemma half_lower (x : E) (r M : ℝ) (hr : 0 ≤ r)
    (h : ∀ᶠ j in G.progress 0, j.m.blur x j.s.energy ≤ M) :
    G.half x r ≤ M := by
  obtain ⟨y,hy,e⟩ := Mist.nearby (G.prog_r 0) (tendsto_const_nhds (x := x))
    (fun j => j.s.energy_cont)
  let z i (j : Stage G) := (G.H i (y j)).half 0 r -
    r * (5*G.tail (y j) (j.s.k - j.s.s) + 2*G.m i*j.s.s)
  have hz i : Tendsto (z i) (G.progress 0) (𝓝 ((G.H i x).half 0 r)) := by
    have c : Continuous (fun x => (G.H i x).half 0 r) := by unfold Book.half Book.tail; fun_prop
    have ht := G.tendsto_tail hy
      ((G.later_far 0).comp (G.prog_s 0))
    have v := (c.continuousAt.tendsto.comp hy).sub (((ht.const_mul 5).add
      ((G.later_s_zero.comp (G.prog_s 0)).const_mul (2*G.m i))).const_mul r)
    simpa only [mul_zero,add_zero,sub_zero] using! v
  refine le_of_tendsto (tendsto_finsetSum _ (fun i _ => hz i)) ?_
  filter_upwards [h,(G.prog_k 0).eventually (eventually_ge_atTop r)] with j b hrk
  rw [e j] at b
  exact (Finset.sum_le_sum (fun i _ => j.s.cost_lower i _ hr hrk)).trans b

/-- Sharp conclusion in the plain case, before optimizing constants. -/
theorem plain (hM : G.M = 0) (d : Drive G) (hc : d.coeff ≤ d.k*3)
    (r : ℝ) (hr : 0 ≤ r) :
    d.k * G.half d.x r ≤ d.target := by
  obtain ⟨C,hC⟩ := G.startup hM d.x
  refine le_of_forall_gt_imp_ge_of_dense fun R hR => ?_
  have c : Continuous (fun a => d.k*C*a + R*(1-a)) := by fun_prop
  have t : Tendsto (fun a => d.k*C*a + R*(1-a)) (𝓝[>] 0) (𝓝 R) := by
    simpa using ((c.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
  refine ge_of_tendsto t ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
  refine (le_div_iff₀' d.hk).mp (G.half_lower d.x r _ hr ?_)
  filter_upwards [d.eventually_force a 1 R ha.1 hR, hC a ha.1] with j f h
  have b := d.compare j.s j.m hM 3 (Or.inr rfl) (by simpa using hc) a 1 R ha.1 ha.2 f
  have e : d.H j.s j.m 1 = j.m.blur d.x j.s.energy := by simp [Drive.H]
  rw [e] at b
  norm_num at b
  refine (le_div_iff₀' d.hk).mpr (b.trans (add_le_add ?_ le_rfl))
  refine (div_le_iff₀ (pow_pos ha.1 _)).mpr ?_
  exact (mul_le_mul_of_nonneg_left h d.hk.le).trans_eq (by ring)
