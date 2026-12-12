module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.HolOne
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ExtractB
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Reading algebraic one-forms on modular curves

An algebraic form on a modular curve model (over ℚ) gives
a weight two cusp form with rational Fourier expansion.
We use directly the comparison formula for germs,
and the cusp rationality property of the model.

Also recorded: for schemes in general, algebraic forms
and extracted forms evaluate holomorphically on disk plots.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry TopologicalSpace Filter Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular
open Analytic Elliptic Geo Cell

namespace HolOne

variable {Y : Type} [TopologicalSpace Y] [Plots Y] {α β : Form Y}

theorem zero : HolOne (0 : Form Y) := by
  intro p z _
  exact ⟨fun _ => 0, analyticAt_const, Eventually.of_forall (fun _ => by simp)⟩

theorem add (h : HolOne α) (g : HolOne β) : HolOne (α + β) := by
  intro p z hp
  obtain ⟨_, hf, e⟩ := h p z hp
  obtain ⟨_, hg, e'⟩ := g p z hp
  refine ⟨_, hf.fun_add hg, ?_⟩
  filter_upwards [e, e'] with t ht ht'
  rw [Form.eval_add, ht, ht', add_smul]

theorem smul (c : ℂ) (h : HolOne α) : HolOne (c • α) := by
  intro p z hp
  obtain ⟨f, hf, e⟩ := h p z hp
  refine ⟨fun t => c * f t, analyticAt_const.mul hf, ?_⟩
  filter_upwards [e] with t ht
  rw [Form.eval_smul, ht, smul_smul]

variable {K : Type} [Field K] (s : K →+* ℂ) {X : SchFT K}

theorem asForm (a : X.AlgForms.E 1) : HolOne (Geo.asForm s a) := by
  refine of_raw (fun x => ?_)
  rw [raw_asForm, stalkForm_apply]
  exact ⟨_, (holizeStalk s x).map_mem (a.app _ ()).property, rfl⟩

theorem extractB [Comparison] (x : (single X).F s 1 1) :
    HolOne (X.extractB s 1 x) := by
  induction x using ((single X).isBC_periodF s 1 1).induction with
  | smul c y =>
    rw [map_smul, SFT.extractB_periodF]
    exact smul c (asForm s _)
  | add _ _ hx hy => rw [map_add]; exact hx.add hy

end HolOne
end OAI.NumberTheory.Transcendence.MixedTate.Modular

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel

open Analytic Modular Form Geo Metric

variable {M : ℕ} (S : CurveModel M)

/-- Forms are determined by the point uniformization too. -/
theorem form_ext (α β : Form (S.X.pt Qc))
    (h : ∀ z : ℍ, α.eval (pointUnif S ∘ ofComplex) z = β.eval (pointUnif S ∘ ofComplex) z) :
    α = β := by
  apply S.ext_ub
  intro z
  let g := toReal (W M)
  have hg := toReal_pos (pos_W (lt_of_lt_of_le (by decide) S.hM))
  let p : ℂ → ℂ := fun t => ↑(g⁻¹ • ofComplex t)
  have hg' : 0 < g⁻¹.det.val := by rw [map_inv, Units.val_inv_eq_inv_val]; exact inv_pos.mpr hg
  have hp : SmoothAt p z :=
    regAt_upper_coe.comp ((regAt_smul_GL hg' _).comp (regAt_ofComplex z.im_pos))
  have hs : SmoothAt (pointUnif S ∘ ofComplex) (p z) :=
    ((S.chart_ub _).iso.holAt.comp ((regAt_smul_GL hg _).comp
      (regAt_ofComplex (show 0 < (p z).im from im_pos _)))).smoothAt
  rw [show S.ubC = (pointUnif S ∘ ofComplex) ∘ p from funext fun t =>
    congrArg S.ub (show ofComplex t = g • ofComplex (p t) by simp [p]),
    α.eval_comp ⟨hs,trivial⟩ hp, β.eval_comp ⟨hs,trivial⟩ hp]
  exact congrArg _ (h (g⁻¹ • ofComplex z))

/-! ### Rationality -/

private structure FixedTaylor (f : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f 0
  fixed (σ : ℂ ≃+* ℂ) (n : ℕ) :
    σ (iteratedDeriv n f 0) = iteratedDeriv n f 0

private theorem FixedTaylor.add {f g} (hf : FixedTaylor f) (hg : FixedTaylor g) :
    FixedTaylor (f+g) where
  analytic := hf.analytic.add hg.analytic
  fixed σ n := by
    rw [iteratedDeriv_add hf.analytic.contDiffAt hg.analytic.contDiffAt, map_add,
      hf.fixed, hg.fixed]

private theorem FixedTaylor.mul {f g} (hf : FixedTaylor f) (hg : FixedTaylor g) :
    FixedTaylor (f*g) where
  analytic := hf.analytic.mul hg.analytic
  fixed σ n := by
    rw [iteratedDeriv_mul hf.analytic.contDiffAt hg.analytic.contDiffAt]
    simp only [map_sum, map_mul, map_natCast, hf.fixed, hg.fixed]

private theorem FixedTaylor.deriv {f} (hf : FixedTaylor f) :
    FixedTaylor (_root_.deriv f) where
  analytic := hf.analytic.deriv
  fixed σ n := by rw [← iteratedDeriv_succ', hf.fixed]

local notation "p" => S.disk 1
local notation "x₀" => S.disk 1 0
local notation "b₀" => Scheme.pt.support (Subtype.val x₀)
local notation "s" => algebraMap ℚ ℂ
local notation "D" => algDiffStalk b₀

private def RatGerm (a : stalk x₀) : Prop :=
  ∀ (U : Opens (S.X.pt Qc)) (hu : x₀ ∈ U) (α : Form _ U), germ hu α = a →
    ∃ f : ℂ → ℂ, FixedTaylor f ∧ ∀ᶠ t in 𝓝 0, α.eval p t = f t • dz

private theorem ratGerm_mk {U : Opens (S.X.pt Qc)} (hu : x₀ ∈ U)
    {α : Form _ U} {f : ℂ → ℂ} (hf : FixedTaylor f)
    (h : ∀ᶠ t in 𝓝 0, α.eval p t = f t • dz) :
    S.RatGerm (germ hu α) := by
  intro _ _ _ e
  refine ⟨_, hf, ?_⟩
  filter_upwards [(S.chart_disk 1).iso.holAt.continuousAt.tendsto.eventually
    ((germ_eq ..).mp e), h] with t eq ht using eq.eval.trans ht

private theorem ratGerm_add {a b} (ha : S.RatGerm a) (hb : S.RatGerm b) :
    S.RatGerm (a+b) := by
  obtain ⟨U,hu,α,β,rfl,rfl⟩ := germ_surj₂ a b
  obtain ⟨_,hf,e⟩ := ha _ hu α rfl
  obtain ⟨_,hg,e'⟩ := hb _ hu β rfl
  rw [← map_add]
  refine S.ratGerm_mk hu (hf.add hg) ?_
  filter_upwards [e,e'] with t et et'
  rw [eval_add, et, et', Pi.add_apply, add_smul]

private theorem raw_germ (u : S.X.X.Os b₀) :
    ∃ f : S.X.pt Qc → ℂ, HolAt f x₀ ∧
      holizeOs s x₀ u = holGerm x₀ f ∧ FixedTaylor (f ∘ p) := by
  obtain ⟨r, hr, rfl⟩ := S.X.X.exists_regAt u
  have hf : HolAt (fun z => z.val.eval r) x₀ := S.X.π.regAt_eval hr
  refine ⟨_, hf, holizeOs_eval s hr,
    holAt_iff.mp (hf.comp (S.chart_disk 1).iso.holAt), fun σ n => ?_⟩
  obtain ⟨a,ha⟩ := S.rational hr n
  exact (congrArg σ ha.symm).trans ((map_ratCast _ _).trans ha)

private theorem ratGerm_basic (u v : S.X.X.Os b₀) :
    S.RatGerm ((stalkForm s x₀).f ((D).of u * (D).Dx v)) := by
  obtain ⟨f,hf,ef,hf'⟩ := S.raw_germ u
  obtain ⟨g,hg,eg,hg'⟩ := S.raw_germ v
  obtain ⟨U,h,hop,hu⟩ := mem_nhds_iff.mp (hf.eventually.and hg.eventually)
  let V : Opens (S.X.pt Qc) := ⟨U,hop⟩
  have hfV : HolOn f V := fun _ hz => (h hz).1
  have hgV : HolOn g V := fun _ hz => (h hz).2
  change x₀ ∈ V at hu
  rw [map_mul, stalkForm_of s hu hfV ef, stalkForm_Dx s hu hgV eg, ← map_mul]
  refine S.ratGerm_mk hu (hf'.mul hg'.deriv) ?_
  have hp := (S.chart_disk 1).iso.holAt
  filter_upwards [hp.eventually, hp.continuousAt.tendsto.eventually
    (V.isOpen.eventually_mem hu), hg'.analytic.eventually_analyticAt] with t ht hm hd
  rw [eval_mul, eval_ofFun ⟨ht.smoothAt, hm⟩, eval_d_ofFun ⟨ht.smoothAt, hm⟩,
    fderiv_dz hd.differentiableAt.hasDerivAt, ← Algebra.smul_def, smul_smul]
  rfl

private theorem ratGerm_ι (a : (D).Omega) (u : S.X.X.Os b₀) :
    S.RatGerm ((stalkForm s x₀).f ((D).of u * (D).ι a)) := by
  induction a using Diff.omega_induction generalizing u with
  | dx c => exact S.ratGerm_basic u c
  | dlog c =>
    rw [Diff.ι_dlog, Diff.units_Dlog, ← mul_assoc, ← map_mul]
    exact S.ratGerm_basic _ _
  | add _ _ ha hb =>
    rw [map_add, mul_add, map_add]
    exact S.ratGerm_add (ha u) (hb u)
  | smul _ _ ha =>
    rw [map_smul, Diff.smul_def, ← mul_assoc, ← map_mul]
    exact ha _

private theorem ratGerm_asForm (a : S.X.AlgForms.E 1) :
    S.RatGerm ((asForm s a).raw x₀) := by
  rw [raw_asForm]
  obtain ⟨b,hb⟩ := (D).gen.surjective (a.app b₀ ())
  have : (D).ι b = algFormGerm a b₀ := congrArg (fun t => t.val) hb
  rw [← this]
  simpa only [map_one,one_mul] using S.ratGerm_ι b 1

open ModularForm

theorem rational_df (a : S.X.AlgForms.E 1) :
    ∃ f : Forms M, S.df f = asForm s a ∧
      ∀ (σ : ℂ ≃+* ℂ) (n : ℕ),
        σ ((qExpansion 1 f).coeff n) = (qExpansion 1 f).coeff n := by
  have := S.neZero
  obtain ⟨f,hf⟩ := (HolOne.asForm s a).df S
  refine ⟨f,hf, fun σ n => ?_⟩
  have w := WidthOk.one f
  obtain ⟨g,hg,eg⟩ := S.ratGerm_asForm a ⊤ trivial (S.df f)
    (by rw [hf,raw_top])
  have e : deriv (S.cuspPrim f 1) =ᶠ[𝓝 0] g := by
    filter_upwards [eg, ball_mem_nhds (0:ℂ) one_pos] with t et ht
    refine smul_dz_inj ?_
    rw [← et, df_disk _ _ _ ht, fderiv_dz
      (S.cuspPrim_analytic f 1 t ht).differentiableAt.hasDerivAt]
  cases n with
  | zero => rw [show (qExpansion 1 f).coeff 0 = 0 by simpa using w.coeff_zero, map_zero]
  | succ n =>
    have : (taylorSeries 0 g).coeff n = (qExpansion 1 f).coeff (n+1) := by
      rw [← taylorSeries_congr e, cuspPrim, S.width_one, SlashAction.slash_one,
        taylorSeries_deriv, PowerSeries.coeff_derivative, w.taylor, diskCoeff]
      push_cast
      field_simp
    rw [← this, coeff_taylorSeries, map_div₀, map_natCast, hg.fixed]

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
