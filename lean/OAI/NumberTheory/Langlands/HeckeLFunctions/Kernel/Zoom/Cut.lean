module

public import OAI.LieTheory.Langlands.SmoothDefs
import OAI.LieTheory.Langlands.Local
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import OAI.LieTheory.Langlands.SmoothBasic
import OAI.LieTheory.Langlands.Deriv
import OAI.LieTheory.Langlands.Ops
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.LieTheory.Langlands.Bump
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Rescaling and cutoffs

Paper 3 §26
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom

open LieTheory.Langlands

/-! ## Rescaling smooth tests -/

section

open Filter LieAlg
open scoped Topology ContDiff

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]

def ball (G : Type) [Group G] [TopologicalSpace G] (ε : ℝ) : Set G :=
  exp '' Metric.closedBall (0 : LieAlg G) ε

def rescale (q : ℝ → G → ℂ) (p : ℝ × LieAlg G) : ℂ :=
  q p.1 (exp (p.1 • p.2))

/-- Scaled family supported on the ε scale. Smoothness through ε=0 will let
us take arbitrary scaled derivatives with the same estimates. -/
structure Zooming (q : ℝ → G → ℂ) : Prop where
  smooth (ε) : Smooth (q ε)
  supp (ε) : 0 < ε → Function.support (q ε) ⊆ ball G ε
  zero : q 0 1 = 0
  scaled (X) : ContDiffAt ℝ ∞ (rescale q) (0, X)

variable {q : ℝ → G → ℂ}

lemma ball_compact (ε : ℝ) : IsCompact (ball G ε) :=
  (isCompact_closedBall _ _).image continuous_exp

def step (v : LieAlg G) (q : ℝ → G → ℂ) (ε : ℝ) : G → ℂ := ε • leftDeriv v (q ε)

private def focus (q : ℝ → G → ℂ) := Function.curry (rescale q)

private lemma step_local (h : Zooming q) (v X : LieAlg G) (ε : ℝ) (g : G)
    (hlog : log g = ε • X)
    (hinv : ∀ᶠ y in 𝓝 g, exp (log y) = y)
    (hc : IsCAt 1 log g) :
    step v q ε g = fderiv ℝ (focus q ε) X (leftDeriv v log g) := by
  by_cases e : ε = 0
  · subst ε
    have : focus q 0 = fun _ => q 0 1 := by funext; simp [focus, rescale]
    simp [this, step]
  let b (t : ℝ) := ε⁻¹ • log (g * exp (t • v))
  have hb : HasDerivAt b (ε⁻¹ • leftDeriv v log g) 0 :=
    (hc.hasDerivAt (by simp) v).const_smul _
  have hb0 : b 0 = X := by simp [b,hlog,inv_smul_smul₀ e]
  have cf : ContDiffAt ℝ ∞ (focus q ε) X :=
    (h.smooth ε).comp_plotAt (plotAt_exp.comp (by fun_prop))
  have df : HasFDerivAt (focus q ε) (fderiv ℝ (focus q ε) X) (b 0) := by
    rw [hb0]
    exact (cf.differentiableAt (by simp)).hasFDerivAt
  have d := df.comp_hasDerivAt _ hb
  rw [map_smul] at d
  change ε • leftDeriv v (q ε) g = _
  rw [← eq_inv_smul_iff₀ e]
  refine (((h.smooth ε).isCAt g).hasDerivAt (by simp) v).unique
    (d.congr_of_eventuallyEq ?_)

  have hp : Tendsto (fun t : ℝ => g * exp (t • v)) (𝓝 0) (𝓝 g) :=
    (tendsto_coord g).comp (by simpa using continuous_id.tendsto (0:ℝ) |>.smul_const v)
  filter_upwards [hp.eventually hinv] with t ht
  simp [focus, b, rescale, smul_inv_smul₀ e, ht]

private lemma step_scaled (h : Zooming q) (v X : LieAlg G) :
    ContDiffAt ℝ ∞ (rescale (step v q)) (0,X) := by
  have cu : ContDiffAt ℝ ∞
      (Function.uncurry (fun p : ℝ × LieAlg G => focus q p.1)) ((0,X),X) :=
    (h.scaled X).comp ((0,X),X) (f := fun z => (z.1.1,z.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have df : ContDiffAt ℝ ∞
      (fun p : ℝ × LieAlg G => fderiv ℝ (focus q p.1) p.2) (0,X) :=
    cu.fderiv contDiffAt_snd (by simp)
  have dlog : IsCAt ∞ (leftDeriv v log) (1:G) :=
    (isCAt_log (n := ∞)).leftDeriv (by simp) v
  have dl : ContDiffAt ℝ ∞
      (fun p : ℝ × LieAlg G => leftDeriv v log (exp (p.1 • p.2))) (0,X) := by
    refine IsCAt.comp_plotAt ?_ (plotAt_exp.comp (by fun_prop))
    simpa
  refine (df.clm_apply dl).congr_of_eventuallyEq ?_

  have hu : Tendsto (fun p : ℝ × LieAlg G => p.1 • p.2) (𝓝 (0,X)) (𝓝 0) := by
    simpa using! (continuous_fst.smul continuous_snd).tendsto ((0:ℝ),X)
  have hg := tendsto_exp_zero.comp hu
  filter_upwards [hu.eventually eventually_log_exp,
    hg.eventually (eventually_eventually_nhds.mpr eventually_exp_log),
    hg.eventually ((isCAt_log (n := 1)).eventually (by simp))]
    with p hlog hinv hc
  exact step_local h v p.2 p.1 _ hlog hinv hc

lemma Zooming.der (h : Zooming q) (v) : Zooming (step v q) where
  smooth ε := ((h.smooth ε).smooth_leftDeriv v).const_smul ε
  supp ε e := by
    intro g hg
    by_contra hn
    have hz : q ε =ᶠ[𝓝 g] 0 := by
      filter_upwards [(ball_compact ε).isClosed.isOpen_compl.mem_nhds hn]
        with y hy using not_not.mp (fun hne => hy (h.supp ε e hne))
    apply hg
    have hd := ((h.smooth ε).isCAt g).hasDerivAt (by simp) v
    have hp : Tendsto (fun t : ℝ => g * exp (t • v)) (𝓝 0) (𝓝 g) :=
      (tendsto_coord g).comp (by simpa using (continuous_id.tendsto (0:ℝ)).smul_const v)
    have : leftDeriv v (q ε) g = 0 :=
      hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq (hz.comp_tendsto hp))
    simp [step, this]
  zero := by simp [step]
  scaled := step_scaled h v

lemma Zooming.bound (h : Zooming q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] 0, ∀ g, ‖q ε g‖ ≤ C * ε := by
  let B := Metric.closedBall (0 : LieAlg G) 1
  have hc : ∀ᶠ ε : ℝ in 𝓝 0, ∀ X ∈ B, ContDiffAt ℝ 1 (rescale q) (ε,X) :=
    (isCompact_closedBall ..).eventually_forall_of_forall_eventually
      (fun X _ => ((h.scaled X).of_le (by simp)).eventually (by simp))
  obtain ⟨δ,d,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hc
  have c : ContDiffOn ℝ 1 (rescale q) (Metric.closedBall 0 δ ×ˢ B) :=
    fun _ hp => (hd hp.1 _ hp.2).contDiffWithinAt
  obtain ⟨C,hC⟩ := c.exists_lipschitzOnWith (by simp)
    ((convex_closedBall ..).prod (convex_closedBall ..))
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..))
  refine ⟨C, C.2, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds 0 d)] with ε e he g
  change 0 < ε at e
  by_cases z : q ε g = 0
  · rw [z, norm_zero]
    positivity
  obtain ⟨Y,hY,rfl⟩ := h.supp ε e z
  have hy : ε⁻¹ • Y ∈ B := by
    simpa [B,norm_smul,abs_of_pos e,inv_mul_le_iff₀ e] using hY

  simpa [Prod.dist_eq, abs_of_pos e, rescale, h.zero, smul_inv_smul₀ e.ne',
    max_eq_left e.le] using
    hC.dist_le_mul (x := (ε, ε⁻¹ • Y)) (y := (0, ε⁻¹ • Y)) ⟨he,hy⟩
      ⟨Metric.mem_closedBall_self d.le,hy⟩

end

/-! ## Radial Lie cutoffs -/

open LieAlg Filter
open scoped Topology ContDiff

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]

/-- A fixed bump applied to the squared radius. -/
structure Shape where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  bound (x) : f x ∈ Set.Icc 0 1
  germ : f =ᶠ[𝓝 0] 1
  van (x) : 1 < x → f x = 0

lemma shape_exists : Nonempty Shape := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  refine ⟨⟨b, b.contDiff, fun _ => ⟨b.nonneg,b.le_one⟩, b.eventuallyEq_one,
    fun x hx => b.zero_of_le_dist ?_⟩⟩
  rw [Real.dist_eq, sub_zero]
  exact hx.le.trans (le_abs_self _)

/-- Scaled cutoffs using a fixed bump for all scales locally.
Only positive, sufficiently small ε will be used. -/
structure IsCut (a : Shape) (θ : ℝ → G → ℝ) : Prop where
  smooth (ε) : Smooth (θ ε)
  bound (ε g) : θ ε g ∈ Set.Icc 0 1
  supp (ε) : 0 < ε → Function.support (θ ε) ⊆ ball G ε
  formula : ∀ᶠ X in 𝓝 (0 : LieAlg G), ∀ ε, θ ε (exp X) = a.f (‖ε⁻¹ • X‖ ^ 2)

lemma cut_exists (a : Shape) : ∃ θ : ℝ → G → ℝ, IsCut a θ := by
  let S := {g : G | IsCAt ∞ log g ∧ exp (log g) = g}
  have hs : S ∈ 𝓝 (1:G) := by
    filter_upwards [(isCAt_log (n := ω)).eventually (by simp), eventually_exp_log]
      with g h i using ⟨h.of_le (by simp),i⟩
  obtain ⟨f,cf,-,sf,bf,gf⟩ := exists_smooth_tsupport_local hs
  let θ (ε : ℝ) g := f g * a.f (‖ε⁻¹ • log g‖ ^ 2)
  have sub ε : Function.support (θ ε) ⊆ Function.support f := by
    intro g h z
    exact h (by simp [θ, z])
  refine ⟨θ,?_,?_,?_,?_⟩
  · intro ε
    apply isC_of_tsupport
    intro g h
    have hg := (sf ((closure_mono (sub ε)) h)).1
    have c : ContDiff ℝ ∞ (fun X : LieAlg G => a.f (‖ε⁻¹ • X‖ ^ 2)) :=
      a.smooth.comp ((contDiff_norm_sq ℝ).comp (contDiff_const.smul contDiff_id))
    exact (cf.isCAt g).mul (hg.postcomp c.contDiffAt)
  · intro ε g
    exact ⟨mul_nonneg (bf g).1 (a.bound _).1,
      (mul_le_of_le_one_left (a.bound _).1 (bf g).2).trans (a.bound _).2⟩
  · intro ε e g h
    refine ⟨log g, ?_, (sf (subset_tsupport _ (sub ε h))).2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! y

    apply h
    unfold θ
    rw [a.van, mul_zero]
    apply one_lt_pow₀ _ (by decide)
    simpa [norm_smul, abs_of_pos e, lt_inv_mul_iff₀ e] using y
  · filter_upwards [eventually_log_exp, tendsto_exp_zero.eventually gf] with X h i ε
    simp [θ,h,i]

variable {a : Shape} {θ : ℝ → G → ℝ}

lemma IsCut.germ (h : IsCut a θ) (ε) : θ ε =ᶠ[𝓝 1] 1 := by
  rw [← map_nhds_exp, EventuallyEq, eventually_map]
  have c : Tendsto (fun X : LieAlg G => ‖ε⁻¹ • X‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun X : LieAlg G => ‖ε⁻¹ • X‖ ^ 2) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [h.formula, c.eventually a.germ] with X f b using (f ε).trans b

lemma IsCut.zooming (h : IsCut a θ) {f : G → ℂ} (c : Smooth f) (h0 : f 1 = 0) :
    Zooming (fun ε g => θ ε g • f g) where
  smooth ε := (h.smooth ε).smul c
  supp ε e _ nz := h.supp ε e (fun z => nz (by simp [z]))
  zero := by simp [h0]
  scaled X := by
    have c₁ : ContDiffAt ℝ ∞
        (fun p : ℝ × LieAlg G => a.f (‖p.2‖ ^ 2)) (0,X) :=
      (a.smooth.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)).contDiffAt
    have c₂ : ContDiffAt ℝ ∞
        (fun p : ℝ × LieAlg G => f (exp (p.1 • p.2))) (0,X) :=
      c.comp_plotAt (plotAt_exp.comp (by fun_prop))
    refine (c₁.smul c₂).congr_of_eventuallyEq ?_
    have hu : Tendsto (fun p : ℝ × LieAlg G => p.1 • p.2) (𝓝 (0,X)) (𝓝 0) := by
      simpa using! (continuous_fst.smul continuous_snd).tendsto ((0:ℝ),X)
    filter_upwards [hu.eventually h.formula] with ⟨ε,Y⟩ w
    by_cases e : ε = 0
    · simp [rescale,e,h0]
    · simp [rescale,w,inv_smul_smul₀ e]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Zoom
