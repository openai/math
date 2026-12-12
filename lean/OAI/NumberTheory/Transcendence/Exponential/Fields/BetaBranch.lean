module

public import OAI.NumberTheory.Transcendence.Exponential.Fields.Gamma
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Incomplete beta primitives on the half-planes

For the beta CM-period argument we need primitives of
`w = t^(r-1) (1-t)^(s-1)`, with `r,s > 0`, `r+s < 1`, on
the closed upper and lower half-planes. They are analytic near the regular
boundary points and match across each boundary arc by an affine map.
They also have finite limits at the three vertices `0,1,∞`.

We construct these by segment integration; at each vertex (in local
coordinates) the derivative norm is a power times a continuous function,
so limits follow by dominated convergence on vertical segments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Beta

open Complex Set Filter Metric MeasureTheory
open scoped Real ComplexConjugate Topology

/-! ## Half-planes -/

/-- `true` indexes upper. -/
def plane (b : Bool) : Set ℂ := if b then {z | 0 ≤ z.im} else {z | z.im ≤ 0}

def reg (b : Bool) : Set ℂ := {z ∈ plane b | z ≠ 0 ∧ z ≠ 1}

variable {b : Bool} {z : ℂ}

theorem plane_true : z ∈ plane true ↔ 0 ≤ z.im := Iff.rfl
theorem plane_false : z ∈ plane false ↔ z.im ≤ 0 := Iff.rfl

theorem closed_plane (b) : IsClosed (plane b) := by
  cases b
  · exact isClosed_le continuous_im continuous_const
  · exact isClosed_le continuous_const continuous_im

def interiorSide (b : Bool) : Set ℂ :=
  im ⁻¹' (if b then Ioi 0 else Iio 0)

theorem closure_side (b) : closure (interiorSide b) = plane b := by
  rw [interiorSide, closure_preimage_im]
  cases b <;> simp <;> rfl

theorem pos_reg (hz : 0 < z.im) : z ∈ reg true :=
  ⟨hz.le, by rintro rfl; simp at hz, by rintro rfl; simp at hz⟩

theorem side_reg (b) : interiorSide b ⊆ reg b := by
  cases b
  · intro z (hz : z.im < 0)
    exact ⟨hz.le, by rintro rfl; simp at hz, by rintro rfl; simp at hz⟩
  · exact fun _ => pos_reg

theorem closure_reg (b) : closure (reg b) = plane b :=
  Subset.antisymm (closure_minimal (fun _ h => h.1) (closed_plane b))
    ((closure_side b) ▸ closure_mono (side_reg b))

theorem preconnected_reg (b) : IsPreconnected (reg b) := by
  have h : Convex ℝ (interiorSide b) := by
    cases b
    · exact convex_halfSpace_lt imLm.isLinear 0
    · exact convex_halfSpace_gt imLm.isLinear 0
  exact h.isPreconnected.subset_closure (side_reg b) (by rw [closure_side]; exact fun _ h => h.1)

theorem conj_plane : conj z ∈ plane (!b) ↔ z ∈ plane b := by
  cases b <;> simp [plane]

theorem conj_reg : conj z ∈ reg (!b) ↔ z ∈ reg b := by
  have h : conj z = 1 ↔ z = 1 := by
    rw [← (starRingEnd ℂ).injective.eq_iff (a := z), map_one]
  simp [reg, conj_plane, h]

theorem real_plane (b) (x : ℝ) : (x : ℂ) ∈ plane b := by cases b <;> simp [plane]

theorem real_reg (b) {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) : (x : ℂ) ∈ reg b :=
  ⟨real_plane _ _, by exact_mod_cast h0, by exact_mod_cast h1⟩

/-! ## Cut domain on the upper side -/

/-- Avoid downward rays. -/
def cuts : Set ℂ := {z | 0 < z.im ∨ z.re ≠ 0 ∧ z.re ≠ 1}

private theorem dist_sq (z w : ℂ) :
    dist z w ^ 2 = (z.re - w.re)^2 + (z.im - w.im)^2 := by
  rw [dist_eq_norm, Complex.sq_norm, normSq_apply, sub_re, sub_im, sq, sq]

private theorem upper_ball (hz : z ∈ reg true) :
    ∃ c r, z ∈ ball c r ∧ I ∈ ball c r ∧ ball c r ⊆ cuts := by
  have hz' := plane_true.mp hz.1
  let R := z.im + z.re ^ 2 + 1
  have hzR : z.im < R := by dsimp [R]; linarith [sq_nonneg z.re]
  have hR := hz'.trans_lt hzR
  let c : ℂ := ⟨z.re,R⟩
  have hc (x : ℝ) : dist (x : ℂ) c ^ 2 = (x - z.re)^2 + R^2 := by
    simp [dist_sq, c]
  have hzlt (x : ℝ) (hne : z ≠ x) : dist z c < dist (x : ℂ) c := by
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, hc, dist_sq]
    have h := sq_pos_of_pos (dist_pos.mpr hne)
    rw [dist_sq, ofReal_re, ofReal_im] at h
    dsimp [c]
    nlinarith only [h, mul_nonneg hz' (sub_nonneg.mpr hzR.le)]
  have hilt (x : ℝ) : dist I c < dist (x : ℂ) c := by
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, hc, dist_sq, I_re, I_im]
    dsimp [c]
    have e : z.re ^ 2 + 1 ≤ R := by dsimp [R]; linarith
    linarith only [sq_nonneg (x - z.re), e, hR]
  refine ⟨c, min (dist ((0 : ℝ) : ℂ) c) (dist ((1 : ℝ) : ℂ) c),
    lt_min (hzlt _ (by simpa using hz.2.1)) (hzlt _ (by simpa using hz.2.2)),
    lt_min (hilt _) (hilt _), ?_⟩
  intro w hw
  by_cases h : 0 < w.im
  · exact Or.inl h
  have hne (x : ℝ) (hlt : dist w c < dist (x : ℂ) c) : w.re ≠ x := by
    rintro rfl
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, hc, dist_sq] at hlt
    dsimp [c] at hlt
    nlinarith only [hlt, h, hR]
  exact Or.inr ⟨hne _ (lt_min_iff.mp hw).1, hne _ (lt_min_iff.mp hw).2⟩

theorem has_primitive {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w cuts) :
    ∃ f : ℂ → ℂ, ∀ z ∈ reg true, ∀ᶠ t in 𝓝 z, HasDerivAt f (w t) t := by
  let f (z : ℂ) := ∫ x : ℝ in 0..1, w (I + x * (z-I)) * (z-I)
  refine ⟨f, fun z hz => ?_⟩
  obtain ⟨c,r,hz,hI,hb⟩ := upper_ball hz
  obtain ⟨F,h0,hF⟩ := (hw.mono hb).isExactOn_ball.with_val_at I 0
  have he : EqOn f F (ball c r) := by
    intro u hu
    let p (x : ℝ) := I + x * (u-I)
    have hp : MapsTo p (uIcc 0 1) (ball c r) := by
      rw [uIcc_of_le zero_le_one]
      exact fun x hx => (convex_ball _ _).add_smul_sub_mem hI hu hx
    have hd (x : ℝ) : HasDerivAt p (u-I) x := by
      simpa [p] using ((ofRealCLM.hasDerivAt (x := x)).mul_const (u-I)).const_add I
    have hc := ((hw.mono hb).continuousOn.comp (fun x _ =>
      (hd x).continuousAt.continuousWithinAt) hp).mul_const (u-I)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => (hF _ (hp hx)).comp x (hd x)) hc.intervalIntegrable).trans (by simp [p,h0])
  filter_upwards [isOpen_ball.mem_nhds hz] with u hu
  exact (hF u hu).congr_of_eventuallyEq (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu))

/-! ## Limits at vertices -/

theorem vertex_limit {f w : ℂ → ℂ} {c : ℂ} (hc : c.im = 0)
    {a : ℝ} (ha : -1 < a) (ha' : a ≤ 0) {g : ℂ → ℝ} (hg : ContinuousAt g c)
    (h : ∀ᶠ z in 𝓝[reg true] c,
      HasDerivAt f (w z) z ∧ ContinuousAt w z ∧ ‖w z‖ = ‖z - c‖^a * g z) :
    ∃ v, Tendsto f (𝓝[reg true] c) (𝓝 v) := by
  obtain ⟨R,hR,h⟩ := nhdsWithin_basis_ball.eventually_iff.mp (h.and
    ((hg.eventually (gt_mem_nhds (lt_add_one (g c)))).filter_mono nhdsWithin_le_nhds))
  let r := R/2
  have hr : 0 < r := half_pos hR
  let s := ball c r ∩ reg true
  let p (z : ℂ) (x : ℝ) := z + x * I
  have dp (z : ℂ) (x) : HasDerivAt (p z) I x := by
    simpa [p] using (ofRealCLM.hasDerivAt (x := x)).mul_const I
  let S := ball c R ∩ reg true
  have hpball {z : ℂ} (hz : z ∈ ball c r) {x} (hx : x ∈ Icc 0 r) :
      p z x ∈ ball c R := by
    have he : dist (p z x) z = x := by simp [p,dist_eq_norm, abs_of_nonneg hx.1]
    rw [mem_ball] at *
    refine (dist_triangle _ z _).trans_lt ?_
    rw [he, ← add_halves R]
    exact add_lt_add_of_le_of_lt hx.2 hz
  have hp {z : ℂ} (hz : z ∈ s) : MapsTo (p z) (uIcc 0 r) S := by
    rw [uIcc_of_le hr.le]
    intro x hx
    refine ⟨hpball hz.1 hx, ?_⟩
    rcases hx.1.eq_or_lt with rfl|hx
    · simpa [p] using hz.2
    · exact pos_reg (by simpa [p] using add_pos_of_nonneg_of_pos (plane_true.mp hz.2.1) hx)
  have hc' (x : ℝ) (hx : x ∈ uIoc 0 r) : p c x ∈ S := by
    rw [uIoc_of_le hr.le] at hx
    exact ⟨hpball (mem_ball_self hr) ⟨hx.1.le,hx.2⟩, pos_reg (by simpa [p,hc] using hx.1)⟩
  let F z (x : ℝ) := w (p z x) * I
  have hi {z} (hz : z ∈ s) : IntervalIntegrable (F z) volume 0 r :=
    (ContinuousOn.intervalIntegrable fun x hx => (((h (hp hz hx)).1.2.1.comp
      (dp _ _).continuousAt).mul_const _).continuousWithinAt)
  let l := 𝓝[reg true] c
  have hs : s ∈ l := nhdsWithin_basis_ball.mem_of_mem hr
  have ht (x) : Tendsto (p · x) l (𝓝 (p c x)) := tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id.add_const _)
  have hint : Tendsto (fun z => ∫ x in 0..r, F z x) l (𝓝 (∫ x in 0..r, F c x)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x => x ^ a * |g c + 1|)
    · filter_upwards [hs] with z hz using (hi hz).aestronglyMeasurable_restrict_uIoc
    · filter_upwards [hs] with z hz
      apply Eventually.of_forall
      intro x hx
      obtain ⟨⟨-,-,he⟩,hg⟩ := h (hp hz (uIoc_subset_uIcc hx))
      rw [uIoc_of_le hr.le] at hx
      have hxle : x ≤ ‖p z x - c‖ := le_trans (by
        simp [p,hc,plane_true.mp hz.2.1]) (im_le_norm _)
      unfold F; rw [norm_mul, norm_I, mul_one, he]
      exact mul_le_mul_of_nonneg_left (hg.le.trans (le_abs_self _)) (by positivity)
        |>.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx.1 hxle ha') (abs_nonneg _))
    · exact (intervalIntegral.intervalIntegrable_rpow' ha).mul_const _
    · exact Eventually.of_forall fun x hx => ((h (hc' x hx)).1.2.1.tendsto.comp (ht x)).mul_const _
  have hf := (h (hc' r (by simp [uIoc_of_le hr.le,hr]))).1.1.continuousAt.tendsto.comp (ht r)
  refine ⟨_, (hf.sub hint).congr' ?_⟩
  filter_upwards [hs] with z hz
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => (h (hp hz hx)).1.1.comp x (dp z x)) (hi hz)]
  simp [p]

/-! ## The beta differential -/

structure Params where
  r : ℚ
  s : ℚ
  hr : 0 < r
  hs : 0 < s
  h : r + s < 1

namespace Params

variable (p : Params)

def u : ℚ := p.r - 1
def v : ℚ := p.s - 1

def B : ℂ := betaQ p.r p.s

def L (z : ℂ) : ℂ := log (z * -I) + π/2 * I
def R (z : ℂ) : ℂ := log ((1-z) * I) - π/2 * I

def w (z : ℂ) : ℂ := exp (L z * p.u + R z * p.v)

theorem slit (hz : z ∈ cuts) : z * -I ∈ slitPlane ∧ (1-z)*I ∈ slitPlane := by
  rcases hz with hz|⟨h0,h1⟩
  · exact ⟨Or.inl (by simpa), Or.inl (by simpa)⟩
  · exact ⟨Or.inr (by simpa), Or.inr (by simp [sub_eq_zero, Ne.symm h1])⟩

theorem reg_cuts (hz : z ∈ reg true) : z ∈ cuts := by
  obtain ⟨_,_,hz,-,h⟩ := upper_ball hz
  exact h hz

theorem w_deriv (hz : z ∈ cuts) :
    HasDerivAt p.w (p.w z * (z⁻¹ * p.u + (-(1-z)⁻¹) * p.v)) z := by
  have hL : HasDerivAt L z⁻¹ z := by
    convert! (((hasDerivAt_id' z).mul_const (-I)).clog (slit hz).1).add_const _ using 1
    field_simp
  have hR : HasDerivAt R (-(1-z)⁻¹) z := by
    convert! ((((hasDerivAt_id' z).const_sub 1).mul_const I).clog (slit hz).2).sub_const _ using 1
    field_simp
  exact ((hL.mul_const _).add (hR.mul_const _)).cexp

theorem w_norm (hz : z ∈ reg true) :
    ‖p.w z‖ = ‖z‖^(p.u : ℝ) * ‖1-z‖^(p.v : ℝ) := by
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hz.2.1),
    Real.rpow_def_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz.2.2))),
    ← Real.exp_add]
  simp [w, norm_exp, L, R, log_re]

variable {x : ℝ}

theorem L_pos (hx : 0 < x) : L x = Real.log x := by
  rw [L, log_ofReal_mul hx (neg_ne_zero.mpr I_ne_zero), log_neg_I]
  ring

theorem L_neg (hx : x < 0) : L x = Real.log (-x) + π * I := by
  rw [L, show ↑x * -I = ↑(-x)*I by push_cast; ring,
    log_ofReal_mul (neg_pos.mpr hx) I_ne_zero, log_I]
  ring

theorem R_pos (hx : x < 1) : R x = Real.log (1-x) := by
  rw [R, show 1-(x : ℂ) = ↑(1-x) by push_cast; rfl,
    log_ofReal_mul (sub_pos.mpr hx) I_ne_zero, log_I]
  ring

theorem R_neg (hx : 1 < x) : R x = Real.log (x-1) - π * I := by
  rw [R, show (1-(x : ℂ))*I = ↑(x-1)*-I by push_cast; ring,
    log_ofReal_mul (sub_pos.mpr hx) (neg_ne_zero.mpr I_ne_zero), log_neg_I]
  ring

theorem w_real (hx : x ∈ Ioo (0 : ℝ) 1) :
    p.w x = (x : ℂ)^((p.r : ℂ)-1) * ((1-x : ℝ) : ℂ)^((p.s : ℂ)-1) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.1.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'),
    w, L_pos hx.1, R_pos hx.2, exp_add, ofReal_log hx.1.le, ofReal_log (sub_pos.mpr hx.2).le]
  simp only [u, v, Rat.cast_sub, Rat.cast_one]

theorem w_middle (hx : x ∈ Ioo (0 : ℝ) 1) : p.w x = conj (p.w x) := by
  simp [w, L_pos hx.1, R_pos hx.2, ← exp_conj]

theorem w_left (hx : x < 0) : p.w x = cisQ p.r * conj (p.w x) := by
  have e : cisQ p.u = cisQ p.r := by simp [cisQ_eq, u]
  rw [w, L_neg hx, R_pos (hx.trans zero_lt_one), ← exp_conj, ← e, coe_cisQ, ← exp_add]
  congr 1
  simp
  ring

theorem w_right (hx : 1 < x) : p.w x = cisQ (-p.s) * conj (p.w x) := by
  have e : cisQ (-p.v) = cisQ (-p.s) := by
    rw [show -p.v = -p.s + 1 by unfold v; ring, cisQ_add, cisQ_one, mul_one]
  rw [w, R_neg hx, L_pos (zero_lt_one.trans hx), ← exp_conj, ← e, coe_cisQ, ← exp_add]
  congr 1
  simp
  ring

theorem w_half : p.w (1 / 2) ∈ qbar := by
  have ha {x : ℂ} (hx : x ∈ qbar) (r : ℚ) : x ^ (r : ℂ) ∈ qbar := by
    rw [← mclass_eq_zero, mclass_cpow, mclass_eq_zero.mpr hx, smul_zero]
  have hw := p.w_real (x := 1 / 2) (by constructor <;> norm_num)
  push_cast at hw
  have e (x : ℚ) : (x : ℂ) - 1 = ↑(x - 1) := by push_cast; rfl
  rw [hw, e, e]
  exact qbar.mul_mem (ha (qbar.div_mem qbar.one_mem (by norm_num)) _)
    (ha (qbar.sub_mem qbar.one_mem (qbar.div_mem qbar.one_mem (by norm_num))) _)

/-! ## Applying vertex limits -/

def infLimit (b : Bool) : Filter ℂ := cocompact ℂ ⊓ 𝓟 (reg b)

variable {f : ℂ → ℂ} (hf : ∀ z ∈ reg true, HasDerivAt f (p.w z) z)

include hf in
theorem lim_zero : ∃ v, Tendsto f (𝓝[reg true] 0) (𝓝 v) := by
  apply vertex_limit (w := p.w) (a := p.u) (g := fun z => ‖1-z‖^(p.v : ℝ)) rfl
  · exact_mod_cast (show -1 < p.u by unfold u; linarith [p.hr])
  · exact_mod_cast (show p.u ≤ 0 by unfold u; linarith [p.hs,p.h])
  · fun_prop (disch := simp)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact ⟨hf z hz, (p.w_deriv (reg_cuts hz)).continuousAt, by rw [sub_zero, p.w_norm hz]⟩

include hf in
theorem lim_one : ∃ v, Tendsto f (𝓝[reg true] 1) (𝓝 v) := by
  apply vertex_limit (w := p.w) (a := p.v) (g := fun z => ‖z‖^(p.u : ℝ)) rfl
  · exact_mod_cast (show -1 < p.v by unfold v; linarith [p.hs])
  · exact_mod_cast (show p.v ≤ 0 by unfold v; linarith [p.hr,p.h])
  · fun_prop (disch := simp)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact ⟨hf z hz, (p.w_deriv (reg_cuts hz)).continuousAt,
    by rw [p.w_norm hz, mul_comm, norm_sub_rev]⟩

omit hf in
private theorem inv_reg (hz : z ∈ reg true) (hne : z ≠ -1) : -z⁻¹ ∈ reg true := by
  refine ⟨?_, neg_ne_zero.mpr (inv_ne_zero hz.2.1), ?_⟩
  · rw [plane_true, neg_im, inv_im, neg_div, neg_neg]
    exact div_nonneg (plane_true.mp hz.1) (normSq_nonneg _)
  · rwa [← inv_neg, Ne, inv_eq_one, neg_eq_iff_eq_neg]

include hf in
theorem lim_inf : ∃ v, Tendsto f (infLimit true) (𝓝 v) := by
  suffices ∃ v, Tendsto (fun z => f (-z⁻¹)) (𝓝[reg true] 0) (𝓝 v) by
    have hi : Tendsto (fun z => -z⁻¹) (infLimit true) (𝓝[reg true] 0) := by
      rw [nhdsWithin, tendsto_inf]
      constructor
      · rw [infLimit, ← cobounded_eq_cocompact]
        simpa using (tendsto_inv₀_cobounded.mono_left
          (inf_le_left (b := 𝓟 (reg true)))).neg
      · rw [tendsto_principal]
        filter_upwards [mem_inf_of_left (isCompact_singleton (x := (-1:ℂ))).compl_mem_cocompact,
          mem_inf_of_right (mem_principal_self (reg true))] with z h hz
        exact inv_reg hz h
    obtain ⟨v,hv⟩ := this
    exact ⟨v, by simpa [Function.comp_def] using hv.comp hi⟩
  apply vertex_limit (w := fun z => p.w (-z⁻¹) * (z^2)⁻¹)
    (a := -(p.u:ℝ) - p.v + (-2)) (g := fun z => ‖z+1‖^(p.v:ℝ)) rfl
  · exact_mod_cast (show -1 < -p.u - p.v + (-2) by unfold u v; linarith [p.h])
  · exact_mod_cast (show -p.u - p.v + (-2) ≤ 0 by unfold u v; linarith [p.hr,p.hs])
  · fun_prop (disch := simp)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds (by simp : (0:ℂ) ≠ -1))] with z hz hn
  have hz0 := hz.2.1
  have hd : HasDerivAt (fun z => -z⁻¹) ((z^2)⁻¹) z := by
    simpa using! (hasDerivAt_inv hz0).neg
  have hzi := inv_reg hz hn
  refine ⟨(hf _ hzi).comp z hd,
    ((p.w_deriv (reg_cuts hzi)).continuousAt.comp (x := z) hd.continuousAt).mul (by fun_prop (disch := simp [hz0])), ?_⟩
  have hzpos := norm_pos_iff.mpr hz0
  rw [sub_zero, norm_mul, p.w_norm hzi, show 1 - -z⁻¹ = (z+1) / z by field_simp; ring,
    norm_neg, norm_inv, norm_div, norm_inv, norm_pow,
    Real.inv_rpow (norm_nonneg _), Real.div_rpow (norm_nonneg _) (norm_nonneg _),
    Real.rpow_add hzpos, sub_eq_add_neg, Real.rpow_add hzpos,
    Real.rpow_neg (norm_nonneg _), Real.rpow_neg (norm_nonneg _),
    Real.rpow_neg (norm_nonneg _), Real.rpow_two]
  ring

/-! ## The branch primitives -/

structure IsPrimitive (g : ℂ → ℂ) : Prop where
  deriv (z : ℂ) : z ∈ reg true → ∀ᶠ t in 𝓝 z, HasDerivAt g (p.w t) t
  zero : g 0 = 0
  cont : ContinuousOn g (plane true)
  infinity : ∃ v, Tendsto g (infLimit true) (𝓝 v)

theorem exists_primitive : ∃ g, p.IsPrimitive g := by
  classical
  obtain ⟨f, hf⟩ := has_primitive (fun z hz => (p.w_deriv hz).differentiableAt.differentiableWithinAt)
  obtain ⟨a,ha⟩ := p.lim_zero fun z hz => (hf z hz).self_of_nhds
  obtain ⟨b,hb⟩ := p.lim_one fun z hz => (hf z hz).self_of_nhds
  obtain ⟨_,hi⟩ := p.lim_inf fun z hz => (hf z hz).self_of_nhds
  let g (z : ℂ) := if z = 0 then 0 else if z = 1 then b-a else f z - a
  have e : EqOn (fun z => f z - a) g ({0,1} : Set ℂ)ᶜ := by simp +contextual [EqOn, g]
  have er : EqOn (fun z => f z - a) g (reg true) :=
    e.mono (fun z hz => by simp [hz.2.1,hz.2.2])
  have hd (z : ℂ) (hz : z ∈ reg true) : ∀ᶠ t in 𝓝 z, HasDerivAt g (p.w t) t := by
    have he : _ =ᶠ[𝓝 z] g := e.eventuallyEq_of_mem
      (((finite_singleton _).insert _).isClosed.isOpen_compl.mem_nhds (by simp [hz.2.1,hz.2.2]))
    filter_upwards [hf z hz, eventually_eventually_nhds.mpr he.symm] with t ht he
    exact (ht.sub_const a).congr_of_eventuallyEq he
  refine ⟨g, hd, by simp [g], ?_, ⟨_, (hi.sub_const a).congr' (er.eventuallyEq_of_mem
    (mem_inf_of_right (mem_principal_self _)))⟩⟩
  intro z hz
  by_cases h : z ∈ ({0,1} : Set ℂ)
  · have hs : plane true ⊆ reg true ∪ {0,1} := by
      simp [subset_def, reg]; tauto
    refine ContinuousWithinAt.mono (continuousWithinAt_union.mpr
      ⟨?_, ((finite_singleton _).insert _).continuousOn g z h⟩) hs
    apply Tendsto.congr' (er.eventuallyEq_of_mem self_mem_nhdsWithin)
    rcases h with rfl | (rfl : z = _)
    · rw [show g 0 = a - a by simp [g]]
      exact ha.sub_const _
    · rw [show g 1 = b - a by simp [g]]
      exact hb.sub_const _
  · simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    exact (hd z ⟨hz,h⟩).self_of_nhds.continuousAt.continuousWithinAt

def F : Bool → ℂ → ℂ
  | true => p.exists_primitive.choose
  | false => (starRingEnd ℂ) ∘ p.exists_primitive.choose ∘ (starRingEnd ℂ)

theorem prim : p.IsPrimitive (p.F true) := p.exists_primitive.choose_spec

theorem continuousOn_F (b : Bool) : ContinuousOn (p.F b) (plane b) := by
  cases b
  · exact continuous_conj.comp_continuousOn
      (p.prim.cont.comp continuous_conj.continuousOn (fun _ => (conj_plane (b := false)).mpr))
  · exact p.prim.cont

theorem infinity_F (b : Bool) : ∃ v, Tendsto (p.F b) (infLimit b) (𝓝 v) := by
  cases b
  · have hc : Tendsto (⇑(starRingEnd ℂ)) (infLimit false) (infLimit true) := by
      apply Tendsto.inf
      · exact conjCLE.toHomeomorph.map_cocompact.le
      · exact tendsto_principal_principal.mpr fun _ => (conj_reg (b := false)).mpr
    obtain ⟨v,hv⟩ := p.prim.infinity
    exact ⟨_, continuous_conj.continuousAt.tendsto.comp (hv.comp hc)⟩
  · exact p.prim.infinity

theorem deriv_lower (hz : z ∈ reg false) :
    ∀ᶠ t in 𝓝 z, HasDerivAt (p.F false) (conj (p.w (conj t))) t := by
  have he := p.prim.deriv _ ((conj_reg (b := false)).mpr hz)
  filter_upwards [continuous_conj.continuousAt.eventually he] with t ht
  simpa only [starRingEnd_self_apply] using! ht.conj_conj

theorem analytic_F (hz : z ∈ reg b) : AnalyticAt ℂ (p.F b) z := by
  refine DifferentiableOn.analyticAt (s := {t | DifferentiableAt ℂ (p.F b) t})
    (fun _ h => DifferentiableAt.differentiableWithinAt h) ?_
  cases b
  · exact (p.deriv_lower hz).mono fun _ ht => ht.differentiableAt
  · exact (p.prim.deriv z hz).mono fun _ ht => ht.differentiableAt

theorem real_cont (b : Bool) : Continuous (fun t : ℝ => p.F b t) :=
  (p.continuousOn_F b).comp_continuous continuous_ofReal (real_plane _)

theorem val_one : p.F true 1 = p.B := by
  have hint := betaIntegral_convergent (u := p.r) (v := p.s)
    (by simpa using p.hr) (by simpa using p.hs)
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    (p.real_cont true).continuousOn ?_ hint
  · rw [ofReal_one, ofReal_zero, p.prim.zero, sub_zero] at h
    exact h.symm
  · intro x hx
    have e := p.w_real hx
    rw [ofReal_sub, ofReal_one] at e
    rw [← e]
    exact (p.prim.deriv _
      (real_reg true hx.1.ne' hx.2.ne)).self_of_nhds.comp_ofReal.hasDerivWithinAt

private theorem cross {x y : ℝ} (hxy : x ≤ y) (k : ℂ)
    (h : ∀ t ∈ Ioo x y, t ≠ 0 ∧ t ≠ 1 ∧ p.w t = k * conj (p.w t)) :
    p.F true y - k * p.F false y = p.F true x - k * p.F false x := by
  rw [← sub_eq_zero]
  have hc : Continuous (fun t : ℝ => p.F true t - k * p.F false t) :=
    (p.real_cont true).sub (continuous_const (y := k) |>.mul (p.real_cont false))
  rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f' := fun _ => 0)
    hxy hc.continuousOn _ (by simp)]
  · simp
  intro t ht
  obtain ⟨h0,h1,e⟩ := h t ht
  have hd := ((p.prim.deriv _ (real_reg _ h0 h1)).self_of_nhds.sub
    ((p.deriv_lower (real_reg _ h0 h1)).self_of_nhds.const_mul k)).comp_ofReal
  rw [conj_ofReal, ← e, sub_self] at hd
  exact hd.hasDerivWithinAt

theorem zero_F (b : Bool) : p.F b 0 = 0 := by
  cases b
  · change conj (p.F true (conj 0)) = 0
    simp [p.prim.zero]
  · exact p.prim.zero

theorem middle (hx : x ∈ Icc (0 : ℝ) 1) : p.F true x = p.F false x := by
  have h := p.cross hx.1 1 (by
    intro t ht
    have h1 := ht.2.trans_le hx.2
    rw [one_mul]
    exact ⟨ht.1.ne', h1.ne, p.w_middle ⟨ht.1,h1⟩⟩)
  simpa [p.zero_F, sub_eq_zero] using h

theorem one_F (b : Bool) : p.F b 1 = p.B := by
  cases b
  · simpa [p.val_one] using (p.middle (right_mem_Icc.mpr zero_le_one)).symm
  · exact p.val_one

theorem left (hx : x < 0) : p.F true x = cisQ p.r * p.F false x := by
  have h := p.cross hx.le _ (fun t ht =>
    ⟨ht.2.ne, (ht.2.trans zero_lt_one).ne, p.w_left ht.2⟩)
  simpa [p.zero_F, sub_eq_zero] using h.symm

theorem right (hx : 1 < x) :
    p.F true x = cisQ (-p.s) * p.F false x + (1 - (cisQ (-p.s) : ℂ)) * p.B := by
  have h := p.cross hx.le _ (fun t ht =>
    ⟨(zero_lt_one.trans ht.1).ne', ht.1.ne', p.w_right ht.1⟩)
  rw [ofReal_one, p.one_F, p.one_F] at h
  rw [sub_mul, one_mul, add_comm]
  exact sub_eq_iff_eq_add.mp h

end Params
end OAI.NumberTheory.Transcendence.Exponential.Beta
