module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Differential
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormOfHol

/-!
# Reading cusp forms from differentials

A smooth form whose germs come from holomorphic one-form germs
has a holomorphic differential evaluation on each holomorphic
curve plot. At a cusp-regular upper-half-plane map this gives
a weight-two cusp form (no assumption on the target). Applied
on a compact modular curve, it recovers the differential as `df`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry UpperHalfPlane TopologicalSpace Filter Topology
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular
open Analytic Elliptic Elliptic.CurveModel

variable {X : Type} [TopologicalSpace X] [Plots X]

/-- Evaluation property. -/
def HolOne (α : Form X) : Prop :=
  ∀ (p : ℂ → X) z, HolAt p z →
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ ∀ᶠ t in 𝓝 z, α.eval p t = f t • dz

namespace HolOne

open Form

section

variable {p : ℂ → X} {z : ℂ} (hp : HolAt p z)

private def Good (p : ℂ → X) (z : ℂ) (a : stalk (p z)) : Prop :=
  ∀ (U : Opens X) (hu : p z ∈ U) (α : Form X U), germ hu α = a →
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ ∀ᶠ t in 𝓝 z, α.eval p t = f t • dz

include hp

private theorem good_mk {U : Opens X} (hu : p z ∈ U) {α : Form X U}
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z)
    (e : ∀ᶠ t in 𝓝 z, α.eval p t = f t • dz) :
    Good p z (germ hu α) := by
  intro _ _ _ h
  refine ⟨_, hf, ?_⟩
  filter_upwards [hp.continuousAt.tendsto.eventually ((germ_eq ..).mp h), e]
    with t eq ht using eq.eval.trans ht

private theorem good_add {a b} (ha : Good p z a) (hb : Good p z b) :
    Good p z (a+b) := by
  obtain ⟨U,hu,α,β,rfl,rfl⟩ := germ_surj₂ a b
  obtain ⟨f,hf,e⟩ := ha _ hu α rfl
  obtain ⟨g,hg,e'⟩ := hb _ hu β rfl
  rw [← map_add]
  refine good_mk hp hu _ (hf.fun_add hg) ?_
  filter_upwards [e,e'] with t et et'
  rw [eval_add, et, et', add_smul]

private theorem good_d (c : HolOs (p z)) :
    Good p z ((ofHol (p z)).f ((holDiffStalk (p z)).Dx c)) := by
  obtain ⟨U,hu,g,hg,rfl⟩ := exists_holGerm c
  have hf := holAt_iff.mp ((hg hu).comp hp)
  rw [ofHol_Dx_holGerm hu hg]
  refine good_mk hp hu _ hf.deriv ?_
  filter_upwards [hp.eventually, hp.continuousAt.tendsto.eventually
    (U.isOpen.eventually_mem hu), hf.eventually_analyticAt] with t ht hm hd
  rw [eval_d_ofFun ⟨ht.smoothAt, hm⟩]
  exact fderiv_dz hd.differentiableAt.hasDerivAt

private theorem good_smul (c : HolOs (p z)) {a} (ha : Good p z a) :
    Good p z ((ofHol (p z)).f ((holDiffStalk (p z)).of c) * a) := by
  obtain ⟨U,hu,α,rfl⟩ := germ_surj a
  obtain ⟨V,hv,g,hg,rfl⟩ := exists_holGerm c
  have hw : p z ∈ U ⊓ V := ⟨hu,hv⟩
  have hg' := hg.mono (show (U ⊓ V : Opens X) ≤ V from inf_le_right)
  obtain ⟨f,hf,e⟩ := ha _ hw _ (germ_restr inf_le_left hw α)
  rw [ofHol_of_holGerm hw hg', ← germ_restr inf_le_left hw α, ← map_mul]
  refine good_mk hp hw _ ((holAt_iff.mp ((hg hv).comp hp)).fun_mul hf) ?_
  filter_upwards [hp.eventually, hp.continuousAt.tendsto.eventually
    ((U ⊓ V : Opens X).isOpen.eventually_mem hw), e] with t ht hm et
  rw [eval_mul, et, eval_ofFun ⟨ht.smoothAt, hm⟩, ← Algebra.smul_def, smul_smul]
  rfl

private theorem good_ι (a : (holDiffStalk (p z)).Omega) :
    Good p z ((ofHol (p z)).f ((holDiffStalk (p z)).ι a)) := by
  induction a using Diff.omega_induction with
  | dx c => exact good_d hp c
  | dlog c =>
    rw [Diff.ι_dlog, Diff.units_Dlog, map_mul]
    exact good_smul hp _ (good_d hp _)
  | add _ _ ha hb =>
    rw [map_add,map_add]
    exact good_add hp ha hb
  | smul _ _ ha =>
    rw [map_smul,Diff.smul_def,map_mul]
    exact good_smul hp _ ha

end

theorem of_raw {α : Form X}
    (h : ∀ x, ∃ a ∈ (holDiffStalk x).cdga.deg 1, (ofHol x).f a = α.raw x) :
    HolOne α := by
  intro p z hp
  obtain ⟨a,ha,e⟩ := h (p z)
  obtain ⟨b,hb⟩ := (holDiffStalk (p z)).gen.surjective ⟨a,ha⟩
  refine good_ι hp b ⊤ trivial α ?_
  have : (holDiffStalk (p z)).ι b = a := congrArg (fun t => t.val) hb
  rw [this, e, raw_of_mem α trivial]

end HolOne

/-! ### Reading a modular form -/

/-- Differential coefficient upstairs (normalized by 2πi). -/
def upstairs (u : ℍ → X) : Form X →ₗ[ℂ] (ℍ → ℂ) where
  toFun α z := (Module.Projective.exists_dual_eq_one ℂ dz_ne_zero).choose
    (α.eval (u ∘ ofComplex) z) / tau
  map_add' α β := funext fun z => by simp [Form.eval_add, add_div]
  map_smul' c α := funext fun z => by simp [Form.eval_smul, mul_div_assoc]

variable {α : Form X} {u : ℍ → X}

theorem upstairs_eq {z : ℍ} {c : ℂ}
    (h : α.eval (u ∘ ofComplex) z = c • dz) : upstairs u α z = c / tau := by
  dsimp [upstairs]
  rw [h, map_smul, (Module.Projective.exists_dual_eq_one ℂ dz_ne_zero).choose_spec]
  simp

theorem upstairs_eq' {z : ℍ} {c : ℂ}
    (h : α.eval (u ∘ ofComplex) z = (tau*c) • dz) : upstairs u α z = c := by
  rw [upstairs_eq h, mul_comm, mul_div_cancel_right₀ _ tau_ne_zero]

namespace HolOne

variable (h : HolOne α) (hu : ∀ z, HolAt u z)

include h hu

theorem eval (z : ℍ) :
    α.eval (u ∘ ofComplex) z = (tau * upstairs u α z) • dz := by
  obtain ⟨_,_,e⟩ := h _ (z : ℂ) ((hu _).comp (regAt_ofComplex z.im_pos))
  rw [e.self_of_nhds, upstairs_eq e.self_of_nhds, mul_div_cancel₀ _ tau_ne_zero]

open ModularForm
open scoped Manifold

theorem holo : MDiff (upstairs u α) := by
  refine mdifferentiable_iff.mpr (fun z hz => DifferentiableAt.differentiableWithinAt ?_)
  obtain ⟨g,hg,e⟩ := h _ z ((hu _).comp (regAt_ofComplex hz))
  refine (hg.differentiableAt.div_const tau).congr_of_eventuallyEq ?_
  filter_upwards [e,(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz]
    with t et ht
  rw [Function.comp_apply, ofComplex_apply_of_im_pos ht]
  exact upstairs_eq (z := ⟨t,ht⟩) et

theorem slash {A : G} (hA : 0 < A.det.val) :
    upstairs u α ∣[(2:ℤ)] A = upstairs (fun z => u (toReal A • z)) α := by
  funext z
  refine (upstairs_eq' ?_).symm
  let g : ℂ → ℂ := fun t => ↑(toReal A • ofComplex t)
  have e : g z = ↑(toReal A • z) := by simp [g]
  have hg : SmoothAt g (z : ℂ) :=
    regAt_upper_coe.comp ((regAt_smul_GL (toReal_pos hA) _).comp (regAt_ofComplex z.im_pos))
  rw [show ((fun z => u (toReal A • z)) ∘ ofComplex) = (u ∘ ofComplex) ∘ g from
      funext fun _ => congrArg u (ofComplex_apply _).symm,
    α.eval_comp ⟨by rw [e]; exact ((hu _).comp (regAt_ofComplex (im_pos _))).smoothAt,
      trivial⟩ hg, e, h.eval hu, map_smul,
    pull_dz (Modular.deriv_smul hA _), smul_smul, slash_jac hA, mul_assoc]

theorem slash_SL (γ : SL(2,ℤ)) :
    upstairs u α ∣[(2:ℤ)] γ = upstairs (fun z => u (γ • z)) α := by
  simpa only [qsl_smul, slash_qsl] using h.slash hu (pos_qsl γ)

theorem invAt {Γ : Subgroup SL(2,ℤ)} (inv : ∀ γ ∈ Γ, ∀ z, u (γ • z) = u z) :
    InvAt 2 Γ (upstairs u α) := by
  intro γ hγ
  rw [h.slash_SL hu, funext (inv γ hγ)]

open Function.Periodic

omit hu in
theorem cusp_infty {r : ℝ} (hr : 0 < r) (p : ℂ → X) (hp : HolAt p 0)
    (e : ∀ z : ℍ, p (qParam r z) = u z) :
    IsZeroAtImInfty (upstairs u α) := by
  obtain ⟨f,hf,ef⟩ := h _ _ hp
  have q : Tendsto (fun z : ℍ => qParam r z) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty hr
  have li := ((hf.continuousAt.tendsto.comp q).mul
    (q.mul_const (tau / r))).div_const tau
  rw [zero_mul, mul_zero, zero_div] at li
  apply li.congr'
  filter_upwards [q.eventually hp.eventually, q.eventually ef] with z hz ez
  symm
  refine upstairs_eq ?_
  have eq : u ∘ ofComplex =ᶠ[𝓝 (z:ℂ)] p ∘ qParam r := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos]
      with w hw
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    exact (e ⟨w,hw⟩).symm
  have hs : SmoothAt (qParam r) (z:ℂ) :=
    (holAt_iff.mpr (analyticAt_const.mul analyticAt_id).div_const.cexp).smoothAt
  rw [α.eval_congr eq, α.eval_comp ⟨hz.smoothAt,trivial⟩ hs, ez, map_smul,
    pull_dz (derivQ r _), smul_smul]
  rfl

open CongruenceSubgroup

theorem global {N : ℕ} [NeZero N] (inv : ∀ γ ∈ Γ(N), ∀ z, u (γ • z) = u z)
    (cusp : ∀ γ : SL(2,ℤ), ∃ r : ℝ, 0 < r ∧ ∃ p : ℂ → X, HolAt p 0 ∧
      ∀ z : ℍ, p (qParam r z) = u (γ • z)) :
    Global 2 (upstairs u α) := by
  refine ⟨h.holo hu, fun hc => ?_, N, inferInstance, h.invAt hu inv⟩
  rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
  intro γ _
  rw [h.slash_SL hu]
  obtain ⟨_,hr,_,hp,e⟩ := cusp γ
  exact h.cusp_infty hr _ hp e

end HolOne

open CongruenceSubgroup

theorem HolOne.df {M : ℕ} (S : CurveModel M) {α : Form (S.X.pt Qc)}
    (h : HolOne α) : ∃ f : Forms M, S.df f = α := by
  have := S.neZero
  have hu (z) : HolAt S.ub z := (S.chart_ub _).iso.holAt
  have inv : ∀ γ ∈ Gamma1 M, ∀ z, S.ub (γ • z) = S.ub z :=
    fun _ hγ => S.ub_gamma hγ
  have g := h.global hu (fun _ hγ => inv _ (gamma_le_gamma1 M hγ))
    (fun γ => ⟨_,Nat.cast_pos.mpr (S.width_pos γ),_,(S.chart_disk γ).iso.holAt,S.disk_q' γ⟩)
  refine ⟨g.bundle (h.invAt hu inv), S.ext_ub (fun z => ?_)⟩
  rw [S.df_eval]
  exact (h.eval hu z).symm

end OAI.NumberTheory.Transcendence.MixedTate.Modular
