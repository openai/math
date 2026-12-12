module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.REquation
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Convex.Continuous

/-!
# Sharp comparison of harmonic metrics

First take symmetric normalization: positivity makes the quadratic terms
favorable and the trace equation rules out any positive growth exponent.
We obtain convergence to a static solution.

Then take asymmetric normalizations. If the endpoint (full one-sided scaling)
had positive growth, tuning the asymmetry would make the difference from the
static solution have a very slow power decay. Its leading term must satisfy the
linearized equation, which rules out such slow decay in this range of weights.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.ODE

open Set Filter Topology Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder Matrix.Norms.Operator
variable {n : Type} [Fintype n] [DecidableEq n]

section

omit [DecidableEq n]

variable {α : Type*} {l : Filter α} {f : α → Mat n} {x : Mat n}
    {a b : α → n → ℂ} {v w : n → ℂ}

lemma lim_mulVec (hf : Tendsto f l (𝓝 x)) (ha : Tendsto a l (𝓝 v)) :
    Tendsto (fun t => f t *ᵥ a t) l (𝓝 (x *ᵥ v)) :=
  ((continuous_fst.matrix_mulVec continuous_snd).tendsto (x, v)).comp (hf.prodMk_nhds ha)

lemma lim_dot (ha : Tendsto a l (𝓝 v)) (hb : Tendsto b l (𝓝 w)) :
    Tendsto (fun t => a t ⬝ᵥ b t) l (𝓝 (v ⬝ᵥ w)) :=
  ((continuous_fst.dotProduct continuous_snd).tendsto (v, w)).comp (ha.prodMk_nhds hb)

lemma lim_psd [l.NeBot] (hf : Tendsto f l (𝓝 x))
    (hp : ∀ᶠ t in l, (f t).PosSemidef) : x.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact tendsto_nhds_unique ((lim_adj hf).congr' (hp.mono fun _ h => h.isHermitian.eq)) hf
  · intro y
    exact ge_of_tendsto (lim_dot tendsto_const_nhds (lim_mulVec hf tendsto_const_nhds))
      (hp.mono fun _ h => h.dotProduct_mulVec_nonneg y)

lemma Growth.psd {d : ℝ} {f : ℝ → Mat n} (hf : Growth d f x)
    (hp : ∀ᶠ t in atTop, (f t).PosSemidef) : x.PosSemidef := by
  refine lim_psd hf.tendsto ?_
  filter_upwards [eventually_ge_atTop 0, hp] with t ht hp
  exact hp.smul (Complex.zero_le_real.mpr (Real.rpow_nonneg ht _))

lemma pull_quad (x g : Mat n) (v : n → ℂ) :
    star v ⬝ᵥ (xᴴ * g * x) *ᵥ v = star (x *ᵥ v) ⬝ᵥ g *ᵥ (x *ᵥ v) := by
  rw [←mulVec_mulVec, ←mulVec_mulVec, dotProduct_mulVec, ←star_mulVec]

lemma trace_energy {g x : Mat n} (hg : g.PosDef) (he : (xᴴ * g * x).trace = 0) : x = 0 := by
  have hz := (hg.posSemidef.conjTranspose_mul_mul_same x).trace_eq_zero_iff.mp he
  classical
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [zero_mulVec]
  by_contra hn
  apply (hg.dotProduct_mulVec_pos hn).ne'
  rw [←pull_quad, hz, zero_mulVec, dotProduct_zero]

end

namespace Harmonic

variable (h : Harmonic n)

lemma hs_quad {g x : Mat n} (hg : g.IsHermitian) (hx : xᴴ = x - ⁅h.Y, g⁆) :
    h.quad g x = xᴴ * g⁻¹ * x + ⁅h.Fᴴ, g⁆ᴴ * g⁻¹ * ⁅h.Fᴴ, g⁆ := by
  rw [quad, hx, adj_lie, hg.eq, conjTranspose_conjTranspose]

lemma square_psd {g x : Mat n} (d : ℝ) (hg : g.PosDef) (hx : xᴴ = x - ⁅h.Y, g⁆) :
    (h.quad g x + (d:ℂ) • ((d:ℂ) • g - x - (x - ⁅h.Y, g⁆))).PosSemidef := by
  have hi := hg.inv.posSemidef
  let y := x - (d:ℂ) • g
  have hy : yᴴ * g⁻¹ * y = xᴴ * g⁻¹ * x + (d:ℂ) • ((d:ℂ) • g - x - xᴴ) := by
    simp only [y, conjTranspose_sub, conjTranspose_smul, hg.isHermitian.eq,
      Complex.star_def, Complex.conj_ofReal, mul_sub, sub_mul,
      mul_smul_comm, smul_mul_assoc, mul_assoc, cancel hg.isUnit, mul_one, one_mul]
    module
  rw [h.hs_quad hg.isHermitian hx, ←hx, add_right_comm, ←hy]
  exact (hi.conjTranspose_mul_mul_same _).add (hi.conjTranspose_mul_mul_same _)

lemma center_converges : ∃ v, Growth 0 (h.g (1/2)) v := by
  rcases (h.g_tidy (1/2)).dichotomy 0 with hv | ⟨d, hd, v, hne, hg⟩
  · exact hv
  exfalso
  have hx := h.grow_X' hg
  have hp := ((h.grow_quad' hg).add ((((hg.const_smul d).sub hx).sub
    (hx.sub (hg.left h.Y))).const_smul d)).psd (by
      filter_upwards [h.center_pos, h.adj_X] with t ht ht' using h.square_psd d ht ht')
  have hv := hg.psd (h.center_pos.mono fun _ hi => hi.posSemidef)
  have hl : 0 < (d:ℂ) * v.trace := mul_pos (by exact_mod_cast hd)
    (lt_of_le_of_ne' hv.trace_nonneg (mt hv.trace_eq_zero_iff.mp hne))
  apply hl.not_ge
  rw [←neg_nonneg]
  refine hp.trace_nonneg.trans (le_of_eq ?_)
  simp [h.trace_residual, h.trace_grad, trace_lie]
  ring

/-- Convergence after symmetric normalization; compatible sl₂-triple. -/
theorem center :
    ∃ c, Tendsto (h.g (1/2)) atTop (𝓝 c) ∧ c.PosDef ∧ h.Static c := by
  obtain ⟨c, hg⟩ := h.center_converges
  have hp := (hg.psd (h.center_pos.mono fun _ hi => hi.posSemidef)).posDef_iff_isUnit.mpr
    (h.lim_unit hg.lim)
  refine ⟨c, hg.lim, hp, ?_⟩
  let x := h.grad (1/2) 0 c
  have hx := h.grow_X' hg
  have ha : xᴴ = x - ⁅h.Y, c⁆ :=
    (hx.adj.congr h.adj_X).unique (hx.sub (hg.left h.Y))
  have t : (h.quad c x).trace = 0 := by rw [← h.lim_eq hg, h.trace_residual]; simp
  rw [h.hs_quad hp.isHermitian ha, trace_add] at t
  have hi := hp.inv.posSemidef
  obtain ⟨t₁, t₂⟩ := (add_eq_zero_iff_of_nonneg
    (hi.conjTranspose_mul_mul_same _).trace_nonneg (hi.conjTranspose_mul_mul_same _).trace_nonneg).mp t
  have e := trace_energy hp.inv t₂
  rw [trace_energy hp.inv t₁] at ha
  exact ⟨by simpa only [conjTranspose_zero, zero_sub, neg_eq_zero] using ha.symm, e, by
    simpa [adj_lie, hp.isHermitian.eq] using congrArg Matrix.conjTranspose e⟩

lemma hs_nonneg (v : Mat n) :
    0 ≤ (vᴴ * ⁅h.F, ⁅h.Fᴴ, v⁆⁆).trace := by
  refine (posSemidef_conjTranspose_mul_self ⁅h.Fᴴ, v⁆).trace_nonneg.trans (le_of_eq ?_)
  rw [adj_lie, conjTranspose_conjTranspose, Ring.lie_def vᴴ, Ring.lie_def h.F,
      sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc,
      ←trace_mul_cycle, mul_assoc]

def factor (p d : ℝ) (i j : n) : ℝ :=
  (d-1-(1-p)*(h.w i-h.w j)) * (d+p*(h.w i-h.w j))

lemma residual_entry {p d : ℝ} {v : Mat n} (hr : h.residual p d v = 0) (i j : n) :
    ⁅h.F, ⁅h.Fᴴ, v⁆⁆ i j = h.factor p d i j * v i j := by
  rw [residual, ←sub_sub, sub_eq_zero] at hr
  rw [←hr, factor]
  simp only [grad, Y, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, lie_diagW]
  push_cast
  ring

omit [Fintype n] [DecidableEq n] in
lemma nz_entry {v : Mat n} (hv : v ≠ 0) : ∃ i j, v i j ≠ 0 := by
  by_contra! he
  exact hv (Matrix.ext he)

lemma resonance {p d : ℝ} {v : Mat n} (hr : h.residual p d v = 0) (hv : v ≠ 0) :
    ∃ i j, v i j ≠ 0 ∧ 0 ≤ h.factor p d i j := by
  by_contra! hall
  let m := ⁅h.F, ⁅h.Fᴴ, v⁆⁆
  have neg (i j) (hn : v i j ≠ 0) : vᴴ j i * m i j < 0 := by
    rw [show m i j = _ from h.residual_entry hr i j, mul_left_comm, conjTranspose_apply]
    exact mul_neg_of_neg_of_pos (by exact_mod_cast hall i j hn)
      ((star_mul_self_nonneg _).lt_of_ne (Ne.symm (mul_ne_zero (by simpa) hn)))
  have nonpos (j i) (_ : i ∈ Finset.univ) : vᴴ j i * m i j ≤ 0 := by
    by_cases he:v i j = 0
    · simp [he]
    · exact (neg i j he).le
  obtain ⟨i, j, hij⟩ := nz_entry hv
  apply (h.hs_nonneg v).not_gt
  simp only [trace, diag_apply, Matrix.mul_apply]
  exact Finset.sum_neg' (fun j _ => Finset.sum_nonpos (nonpos j))
    ⟨j, Finset.mem_univ _, Finset.sum_neg' (nonpos j) ⟨i, Finset.mem_univ _, neg i j hij⟩⟩

end Harmonic

omit [DecidableEq n] in
lemma Growth.entry {d : ℝ} {f : ℝ → Mat n} {x} (hf : Growth d f x) (i j : n) :
    Growth d (fun t => f t i j) (x i j) :=
  hf.map (entryLinearMap ℂ ℂ i j).toContinuousLinearMap

private lemma convex_bound (d : ℝ → ℝ)
    (h : ∀ p, ∃ s, ∀ q, d p ≤ d q + (q-p)*s) : Continuous d := by
  refine continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ ⟨convex_univ, ?_⟩)
  intro x _ y _ a b ha hb e
  simp only [smul_eq_mul]
  obtain ⟨s, hs⟩ := h (a*x+b*y)
  linear_combination a * hs x + b * hs y - (d (a*x+b*y) + (a*x+b*y)*s) * e

private lemma slow (d : ℝ → ℝ) (hd : Continuous d) (hd0 : 0 < d 0) (hd1 : d (1/2) < 0) :
    ∃ p ∈ Ioo (0:ℝ) (1/2), d p < 0 ∧ -p < d p ∧ d (1/2) < d p := by
  let b := d (1/2)
  have hb : b < 0 := hd1
  have ct : Continuous (fun p => d p - (max (-p) b) / 2) := by fun_prop
  obtain ⟨p, hp, e⟩ := intermediate_value_Ioo' (show (0:ℝ) ≤ 1/2 by norm_num)
    ct.continuousOn (show 0 ∈ Ioo _ _ from ⟨by
      change b - max _ b / 2 < 0; linarith [le_max_right (-(1/2)) b], by simpa [hb.le]⟩)
  refine ⟨p, hp, ?_⟩
  have hm : max (-p) b < 0 := max_lt (neg_neg_of_pos hp.1) hb
  change d p - max _ b / 2 = 0 at e
  exact ⟨by linarith, by linarith [le_max_left (-p) b], by change b < _; linarith [le_max_right (-p) b]⟩

namespace Harmonic

variable (h : Harmonic n)

theorem right_limit : ∃ v, Growth 0 (h.g 0) v := by
  obtain ⟨c, hc, _, hs⟩ := h.center
  let f (p t : ℝ) := h.g p t - c
  suffices ∃ v, Growth 0 (f 0) v by
    obtain ⟨v, hv⟩ := this
    exact ⟨_, by simpa [f] using hv.add (Growth.const c)⟩
  by_contra hn
  have nz (p) : ¬ f p =ᶠ[atTop] 0 := by
    intro he
    refine hn ⟨0, (Growth.zero _).congr ?_⟩
    filter_upwards [he, eventually_all.mpr (fun i => eventually_all.mpr (h.shift hs 0 p i))]
      with t he he'
    ext i j
    change h.g p t - c = 0 at he
    simp only [f, he', he, Matrix.zero_apply, mul_zero]
  choose d v hv hg using fun p => ((h.g_tidy p).sub (.const c)).lead (nz p)
  have bound (p q) (i j) (hij : v p i j ≠ 0) :
      d p ≤ d q + (q-p)*(h.w i - h.w j) :=
    ((hg p).entry i j).le hij
      ((((hg q).entry i j).shift _).congr (EventuallyEq.symm (h.shift hs p q i j)))
  have ct : Continuous d := convex_bound d fun p => by
    obtain ⟨i, j, hij⟩ := nz_entry (hv p)
    exact ⟨_, fun q => bound p q i j hij⟩
  have d₀ : 0 < d 0 := by
    contrapose! hn
    rcases hn.lt_or_eq with a|a
    · exact ⟨_, (hg 0).weaken a⟩
    · exact ⟨_, a ▸ hg 0⟩
  have d₁ : d (1/2) < 0 := (hg _).lt (hv _)
    (Growth.at_zero.mpr (by simpa using! hc.sub_const c))
  obtain ⟨p, ⟨hp0, hp1⟩, hd, hd', hd''⟩ := slow d ct d₀ d₁
  obtain ⟨i, j, hij, hf⟩ := h.resonance (h.linearized hs hd (hg p)) (hv p)
  have hw : 0 < (h.w i - h.w j : ℝ) := by
    by_contra! hw
    linarith [bound p (1/2) i j hij, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp1.le) hw]
  have hw' : 1 ≤ (h.w i - h.w j : ℝ) := by
    norm_cast at hw ⊢
  exact hf.not_gt (mul_neg_of_neg_of_pos
    (by linarith [mul_pos (show 0 < 1-p by linarith) hw])
    (by linarith [mul_le_mul_of_nonneg_left hw' hp0.le]))

/-- Limit for left normalization, preserving the weight filtration. Also gives
limiting logarithmic velocity by differentiating the convergence. -/
theorem left_limit : ∃ v, Growth 0 (h.g 1) v ∧ IsUnit v ∧
    (∀ i j, h.w j < h.w i → v i j = 0) ∧
    Tendsto h.T atTop (𝓝 (v⁻¹ * h.Y * v)) := by
  obtain ⟨u, hu⟩ := h.right_limit
  let v := uᴴ
  have hv : Growth 0 (h.g 1) v := hu.adj.congr (by simpa only [sub_zero] using! h.adj_g 0)
  have he := h.lim_unit hv.lim
  refine ⟨v, hv, he, ?_, ?_⟩
  · intro i j hij
    have hz : Growth ((0-1)*(h.w i - h.w j : ℝ)) (fun t => h.g 1 t i j) (u i j) := by
      rw [←zero_add ((0-1)*_)]
      exact ((hu.entry i j).shift _).congr
        (EventuallyEq.symm (by simpa only [sub_zero] using! h.shift h.static_zero 1 0 i j))
    exact (hv.entry i j).unique (hz.weaken (mul_neg_of_neg_of_pos
      (by norm_num) (sub_pos.mpr (by exact_mod_cast hij))))
  · have hg : Growth 0 (fun t => h.g 1 t * h.T t) (h.Y * v) := by
      simpa [grad, X, U, scale.zero, Ring.lie_def, mul_sub] using
        (h.grow_X' hv).add (hv.right_mul h.Y)
    rw [mul_assoc]
    refine ((lim_inv hv.lim he).mul hg.lim).congr' ?_
    filter_upwards [h.unit 1] with t ht
    rw [← mul_assoc, mat_inv_mul ht, one_mul]

end Harmonic

namespace Growth

omit [DecidableEq n]

variable {f : ℝ → Mat n} {x : Mat n} {g h : ℝ → n → ℂ} {v w : n → ℂ}
    {a b : ℝ}

lemma mat (hf : ∀ i j, Growth a (fun t => f t i j) (x i j)) :
    Growth a f x :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hf i j

lemma vec (hg : ∀ i, Growth a (fun t => g t i) (v i)) :
    Growth a g v :=
  tendsto_pi_nhds.mpr fun i => hg i

lemma mulVec (hf : Growth a f x) (hg : Growth b g v) :
    Growth (a+b) (fun t => f t *ᵥ g t) (x *ᵥ v) :=
  (lim_mulVec hf.tendsto hg.tendsto).congr' (by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [smul_mulVec, mulVec_smul, smul_smul, neg_add, mon.add ht])

lemma inner (hg : Growth a g v) (hh : Growth b h w) :
    Growth (a+b) (fun t => star (g t) ⬝ᵥ h t) (star v ⬝ᵥ w) :=
  (lim_dot hg.tendsto.star hh.tendsto).congr' (by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [star_smul, mon.star, smul_dotProduct, dotProduct_smul, smul_smul, neg_add, mon.add ht])

open Asymptotics in
lemma le_bigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : ℝ → E} {c : E} (hp : Growth a p c) (hc : c ≠ 0)
    (h : p =O[atTop] fun t => t ^ b) : a ≤ b := by
  by_contra! hlt
  apply hc
  refine hp.unique <| (((Growth.power (-a)).bigO).smul h).trans_tendsto ?_
  refine (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [smul_eq_mul, ← Real.rpow_add ht, show -(a-b) = -a+b by ring]

end Growth

namespace scale

lemma term {p : ℝ} (hp : 0 < p) (s a : ℤ) (c : ℂ) (h : a < s → c = 0) :
    Growth (p*a) (fun t => mon (p*s) t * c) (if s = a then c else 0) := by
  rcases lt_trichotomy s a with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne]
    exact (Growth.mono _ c).weaken (mul_lt_mul_of_pos_left (by exact_mod_cast hlt) hp)
  · rw [ite_eq_left rfl]; exact Growth.mono _ c
  · simpa [h hgt] using Growth.zero (E:=ℂ) (p*a)

lemma vec {p : ℝ} (hp : 0 < p) (w : n → ℤ) (a : ℤ) (v : n → ℂ)
    (hv : ∀ i, a < w i → v i = 0) :
    Growth (p*a) (fun t => scale w p t *ᵥ v) (fun i => if w i = a then v i else 0) := by
  refine .vec fun i => ?_
  simpa only [scale, mulVec_diagonal] using term hp _ _ _ (hv i)

lemma change {p : ℝ} (hp : 0 < p) (w w' : n → ℤ) (a : ℤ) (x : Mat n)
    (hx : ∀ i j, a < w i - w' j → x i j = 0) :
    ∃ y, Growth (p*a) (fun t => scale w p t * x * scale w' (-p) t) y := by
  refine ⟨.of (fun i j => if w i - w' j = a then x i j else 0), .mat fun i j => ?_⟩
  refine (term hp _ _ _ (hx i j)).congr ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [scale, scale, mul_diagonal, diagonal_mul, mul_right_comm (mon (p*_) t) (x i j), ←mon.add ht]
  congr 2; push_cast; ring

end scale

namespace Harmonic

variable (h : Harmonic n)

lemma recover {t : ℝ} (ht : 0 < t) :
    scale h.w (1/2) t * h.g (1/2) t * scale h.w (1/2) t = h.H t := by
  rw [g, show (1:ℝ)-1/2=1/2 by norm_num, scale.neg h.w ht]
  simp [mul_assoc, cancel (scale.unit _ ht _)]

lemma vec (a : ℤ) (v : n → ℂ) (hv : ∀ i, a < h.w i → v i = 0) :
    ∃ v', Growth a (fun t => h.H t *ᵥ v) v' := by
  obtain ⟨u, hu⟩ := h.right_limit
  have hg := hu.mulVec (scale.vec zero_lt_one _ a v hv)
  rw [one_mul, zero_add] at hg
  refine ⟨_, hg.congr ?_⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [mulVec_mulVec, g_zero, mul_assoc, ←scale.add _ ht, neg_add_cancel, scale.zero, mul_one]

/-- Growth criterion for the weight filtration. -/
lemma criterion (a : ℤ) (v : n → ℂ) :
    (∀ i, a < h.w i → v i = 0) ↔
    (fun t => star v ⬝ᵥ h.H t *ᵥ v) =O[atTop] fun t => t ^ (a:ℝ) := by
  constructor
  · intro hv
    obtain ⟨_, hg⟩ := h.vec a v hv
    simpa using ((Growth.const v).inner hg).bigO
  · intro hb i hi
    by_contra hn
    obtain ⟨j, hj, hle⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => v i ≠ 0)) h.w
      ⟨i, by simpa⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hle
    have hv := scale.vec (show (0:ℝ)<1/2 by norm_num) h.w (h.w j) v
      (fun k hk => not_ne_iff.mp fun hh => hk.not_ge (hle k hh))
    obtain ⟨_, hc, hp, _⟩ := h.center
    have hg := hv.inner ((Growth.at_zero.mpr hc).mulVec hv)
    rw [zero_add, ←add_mul, add_halves, one_mul] at hg
    have ha : (a:ℝ) < h.w j := by exact_mod_cast hi.trans_le (hle i hn)
    apply ha.not_ge
    refine (hg.congr ?_).le_bigO (hp.dotProduct_mulVec_pos ?_).ne' hb
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [←pull_quad, scale.adj, h.recover ht]
    · intro e; exact hj (by simpa using congrFun e j)

/-- Adjoint of any lowering operator. -/
lemma adjoint (M : Mat n) (hm : ∀ i j, -2 < h.w i - h.w j → M i j = 0) :
    ∃ v, Growth (-2) (fun t => (h.H t)⁻¹ * Mᴴ * h.H t) v := by
  obtain ⟨s, hs, hu, _⟩ := h.left_limit
  obtain ⟨_, hm'⟩ := scale.change zero_lt_one _ _ _ _ hm
  have hg := ((Growth.at_zero.mpr (lim_inv hs.lim hu)).mul hm'.adj).mul hs
  norm_num only [one_mul, Int.cast_neg, Int.cast_ofNat, zero_add, add_zero] at hg
  refine ⟨_, hg.congr ?_⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  simpa only [conjTranspose_mul, scale.adj, mul_assoc, sub_self, neg_zero, scale.zero, mul_one, one_mul]
    using (h.transport_adj ht 1 Mᴴ).symm

end Harmonic

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.ODE
