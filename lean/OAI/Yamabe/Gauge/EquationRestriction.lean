module
public import OAI.Yamabe.Gauge.Restriction
public import OAI.Yamabe.Gauge.ConfigurationAction
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Instances.RealVectorSpace
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Monopole.OperatorNaturality
import OAI.Yamabe.Monopole.EquationPullback
import OAI.Yamabe.Monopole.SpinGaugeLie
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Manifolds.Bundle.MixedGaugeAction
import OAI.Yamabe.Gauge.SobolevEquation
import OAI.Yamabe.Gauge.SmoothGauges
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Manifolds.Bundle.SobolevMaps
import OAI.Yamabe.Manifolds.Lie.Adjoint
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-!
# Restriction intertwines equations and gauge actions

* Configurations: restriction is continuous (even smooth) by the family
  Mix criterion, and affine because its finite differences don't depend
  on the basepoint.
* Residuals: restriction preserves Sobolev regularity again by Mix;
  continuous linearity may then be checked after pointwise evaluation.

Once we have maps with the prescribed formulas for values, the functorial
identities follow directly there.
-/

public noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Gauge.Restriction
open Yamabe.Manifolds Yamabe.Sobolev Yamabe.Monopole
open scoped Yamabe.NormedInstances

/-! ## Continuous affine maps -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma exists_clm {f : E → F} (hf : Continuous f)
    (ha : ∀ x y, f (x + y) = f x + f y) :
    ∃ L : E →L[ℝ] F, ⇑L = f := by
  let add : E →+ F := AddMonoidHom.mk' f ha
  exact ⟨add.toRealLinearMap hf, rfl⟩

/-- Exhibit an affine map by showing its finite differences are
independent of basepoint. -/
private lemma exists_cam {f : E → F} (hf : Continuous f)
    (ha : ∀ x x' y, f (x + y) - f x = f (x' + y) - f x') :
    ∃ A : E →ᴬ[ℝ] F, ⇑A = f := by
  have h (x y : E) : f (x + y) - f x = f y - f 0 := by
    simpa only [zero_add] using ha x 0 y
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] F, ⇑L = fun y => f y - f 0 := by
    apply exists_clm (hf.sub continuous_const)
    intro x y
    change f (x + y) - f 0 = (f x - f 0) + (f y - f 0)
    rw [← h x y, add_comm (f x - f 0), sub_add_sub_cancel]
  refine ⟨⟨⟨f, L, ?_⟩, hf⟩, rfl⟩
  intro x y
  change f (y + x) = L y + f x
  rw [add_comm y, hL]
  exact sub_eq_iff_eq_add.mp (h x y)

end

/-! ## Bundle facts -/

private lemma bundle_good {X : Type} [TopologicalSpace X] [Space X]
    (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] : B.Regular ⊤ := Fact.out

private lemma rot_good {X : Type} [TopologicalSpace X] [Space X]
    (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] : B.rotationBundle.Regular ⊤ :=
  (bundle_good B).push SpinGaugeGroup.rot

section

sobModels X₁ E₁
sobModels X₂ E₂
variable [CompactSpace X₁] [CompactSpace X₂]
variable {B₁ : Bundle X₁ SpinGaugeGroup} {B₂ : Bundle X₂ SpinGaugeGroup}
  [Fact (B₁.Regular ⊤)] [Fact (B₂.Regular ⊤)]
variable {r : Restriction B₁ B₂}
variable {q₁ : Equation X₁} {q₂ : Equation X₂}

omit [FiniteDimensional ℝ E₁] [DimensionLEFour E₁] [T2Space X₁] [SecondCountableTopology X₁]
    [LocallyCompactSpace X₁] [Unparameterized X₁] [RegularModel X₁ ⊤] [FiniteDimensional ℝ E₂] [DimensionLEFour E₂] [T2Space
    X₂] [SecondCountableTopology X₂] [LocallyCompactSpace X₂] [Unparameterized X₂] [RegularModel X₂ ⊤] [CompactSpace
    X₁] [CompactSpace X₂] [Fact (B₁.Regular ⊤)] in
private lemma pull_bundle_good (hr : r.Regular) : (B₂.pull r.f).Regular ⊤ :=
  (bundle_good B₂).pull hr.sm

omit [FiniteDimensional ℝ E₁] [DimensionLEFour E₁] [T2Space X₁] [SecondCountableTopology X₁]
    [LocallyCompactSpace X₁] [Unparameterized X₁] [RegularModel X₁ ⊤] [FiniteDimensional ℝ E₂] [DimensionLEFour E₂] [T2Space
    X₂] [SecondCountableTopology X₂] [LocallyCompactSpace X₂] [Unparameterized X₂] [RegularModel X₂ ⊤] [CompactSpace
    X₁] [CompactSpace X₂] [Fact (B₁.Regular ⊤)] [Fact (B₂.Regular ⊤)] in
private lemma rot_smoothBundleMap (hr : r.Regular) :
    (B₂.rotationBundle.pull r.f).SmoothBundleMap B₁.rotationBundle ⊤ (SpinGaugeGroup.rot ∘ r.u) :=
  hr.hsm.push SpinGaugeGroup.rot

omit [DimensionLEFour E₁] [T2Space X₁] [SecondCountableTopology X₁] [LocallyCompactSpace X₁] [Unparameterized X₁]
    [RegularModel X₁ ⊤] [DimensionLEFour E₂] [T2Space X₂] [SecondCountableTopology X₂] [LocallyCompactSpace X₂]
    [Unparameterized X₂] [RegularModel X₂ ⊤] [CompactSpace X₁] [CompactSpace X₂] [Fact (B₁.Regular ⊤)] [Fact (B₂.Regular
    ⊤)] in
private lemma diff_inv (hr : r.Regular) (x : X₁) : (diff r.f x).IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective _
    (LinearMap.ker_eq_bot.mpr (hr.bij x).injective)
    (LinearMap.range_eq_top.mpr (hr.bij x).surjective), rfl⟩

omit [DimensionLEFour E₁] [T2Space X₁] [SecondCountableTopology X₁] [LocallyCompactSpace X₁] [Unparameterized X₁]
    [DimensionLEFour E₂] [T2Space X₂] [SecondCountableTopology X₂] [LocallyCompactSpace X₂] [Unparameterized X₂]
    [CompactSpace X₁] [CompactSpace X₂] [Fact (B₁.Regular ⊤)] in
private lemma good_pull (hr : r.Regular) (hq : q₂.RegularBackground B₂.rotationBundle) :
    (q₂.pull r.f).RegularBackground (B₂.rotationBundle.pull r.f) :=
  hq.pull hr.sm (diff_inv hr) (rot_good B₂)

omit [DimensionLEFour E₁] [T2Space X₁] [SecondCountableTopology X₁] [LocallyCompactSpace X₁] [Unparameterized X₁]
    [DimensionLEFour E₂] [T2Space X₂] [SecondCountableTopology X₂] [LocallyCompactSpace X₂] [Unparameterized X₂]
    [CompactSpace X₁] [CompactSpace X₂] in
theorem Regular.good (hr : r.Regular) (hf : r.Fits q₁ q₂) (hq : q₂.RegularBackground B₂.rotationBundle) :
    q₁.RegularBackground B₁.rotationBundle := by
  rw [hf]
  exact (good_pull hr hq).frame
    ((rot_good B₂).pull hr.sm) (rot_good B₁) (rot_smoothBundleMap hr)

/-! ## Configurations -/

private def rawX (r : Restriction B₁ B₂) {m : ℕ} (x : ConfigurationSpace B₂ m) : Configuration X₁ :=
  (B₂.pull r.f).act B₁ r.u (Configuration.pull r.f (configuration x))

omit [CompactSpace X₁] in
private lemma xmix_rawX (hr : r.Regular) {m : ℕ} [HighOrder m] (x : ConfigurationSpace B₂ m)
    (p : X₁) :
    B₁.MixedConfig ⊤ m (rawX r) x p := by
  have h := (xMix_cfg x (r.f p)).pull (bundle_good B₂ _) (hr.sm p) (hr.bij p).surjective
  exact h.act (pull_bundle_good hr p) (bundle_good B₁ p) (Bundle.SmoothBundleMapAt.mixedMapWithin (hr.hsm p))

omit [FiniteDimensional ℝ E₁] [DimensionLEFour E₁] [T2Space X₁] [SecondCountableTopology X₁]
    [LocallyCompactSpace X₁] [Unparameterized X₁] [RegularModel X₁ ⊤] [FiniteDimensional ℝ E₂] [DimensionLEFour E₂] [T2Space
    X₂] [SecondCountableTopology X₂] [LocallyCompactSpace X₂] [Unparameterized X₂] [RegularModel X₂ ⊤] [CompactSpace
    X₁] [CompactSpace X₂] [Fact (B₁.Regular ⊤)] [Fact (B₂.Regular ⊤)] in
private lemma diff_rawX {m : ℕ} (x y : ConfigurationSpace B₂ m) :
    rawX r (x + y) - rawX r x =
      Configuration.linAct r.u (Configuration.pull r.f y.val) := by
  unfold rawX Bundle.act
  rw [Bundle.actWithin_sub_actWithin, config_add]
  unfold Configuration.pull
  rw [Configuration.pullW_add, add_sub_cancel_left]

private lemma exists_pullbackConfig (hr : r.Regular) (m : ℕ) [HighOrder m] :
    ∃ F : ConfigurationSpace B₂ m →ᴬ[ℝ] ConfigurationSpace B₁ m, ∀ x, configuration (F x) = rawX r x := by
  let f : ConfigurationSpace B₂ m → ConfigurationSpace B₁ m := fun x => toConfigurationSpace B₁ m (rawX r x)
  have hf : Smooth ⊤ f := fun x => (xMix_iff.mp (xmix_rawX hr x)).2
  have he (x) : configuration (f x) = rawX r x :=
    config_toConfigurationSpace (xMix_iff.mp (xmix_rawX hr x)).1.self_of_nhds
  have ha (x x' y) : f (x + y) - f x = f (x' + y) - f x' := by
    apply HilbertSections.val_injective
    rw [← config_sub_config, ← config_sub_config, he, he, he, he, diff_rawX, diff_rawX]
  obtain ⟨F, hF⟩ := exists_cam hf.continuous ha
  exact ⟨F, fun x => by rw [hF, he]⟩

theorem Regular.config_pullbackConfig (hr : r.Regular) (m : ℕ) [HighOrder m] (x : ConfigurationSpace B₂ m) :
    configuration (r.pullbackConfig m x) = (B₂.pull r.f).act B₁ r.u (Configuration.pull r.f (configuration x)) :=
  Classical.epsilon_spec (exists_pullbackConfig hr m) x

theorem Regular.contLinear_pullbackConfig_val (hr : r.Regular) (m : ℕ) [HighOrder m]
    (x : ConfigurationSpace B₂ m) :
    ((r.pullbackConfig m).contLinear x).val = Configuration.linAct r.u (Configuration.pull r.f x.val) := by
  rw [← diff_rawX (r := r) (0 : ConfigurationSpace B₂ m) x, zero_add]
  have h : (r.pullbackConfig m).contLinear x = r.pullbackConfig m x - r.pullbackConfig m 0 := by
    simpa only [vsub_eq_sub, sub_zero] using (r.pullbackConfig m).contLinear_map_vsub x 0
  rw [h, ← config_sub_config, Regular.config_pullbackConfig hr, Regular.config_pullbackConfig hr]
  rfl

/-! ## Residuals -/

private lemma sobolev_rawY (hr : r.Regular) {m : ℕ} [HighOrder m] (y : OutputSpace B₂ m) :
    B₁.equationTarget.SobolevSection m (Output.act r.u (y.val ∘ r.f)) := by
  have h₁ : B₁.equationTarget.Regular ⊤ := (bundle_good B₁).push SpinGaugeGroup.out
  have h₂ : B₂.equationTarget.Regular ⊤ := (bundle_good B₂).push SpinGaugeGroup.out
  have h' : (B₂.pull r.f).equationTarget.SobolevSection m (y.val ∘ r.f) :=
    y.property.pull h₂ hr.sm hr.bij
  have h₁₂ : (B₂.pull r.f).equationTarget.Regular ⊤ := h₂.pull hr.sm
  refine (Bundle.sob_iff h₁).mpr fun p => ?_
  exact ((Bundle.sob_iff h₁₂).mp h' p).output_act (Bundle.SmoothBundleMapAt.mixedMapWithin (hr.hsm p))

private lemma exists_pullbackOutput (hr : r.Regular) (m : ℕ) [HighOrder m] :
    ∃ F : OutputSpace B₂ m →L[ℝ] OutputSpace B₁ m, ∀ y, (F y).val = Output.act r.u (y.val ∘ r.f) :=
  ⟨HilbertSections.lift (fun p => (SpinGaugeGroup.out (r.u p)).toContinuousLinearMap.comp (HilbertSections.eval (r.f p)))
     (sobolev_rawY hr),
   fun _ => rfl⟩

theorem Regular.pullbackOutput_val (hr : r.Regular) (m : ℕ) [HighOrder m] (y : OutputSpace B₂ m) :
    (r.pullbackOutput m y).val = Output.act r.u (y.val ∘ r.f) :=
  Classical.epsilon_spec (exists_pullbackOutput hr m) y

/-! ## Gauge groups -/

-- The local mixed regularity criterion proves simultaneously that the raw gauge
-- formula defines a Sobolev gauge and is smooth in the input gauge.
private lemma exists_pullbackGauge (hr : r.Regular) (m : ℕ) [HighOrder m] :
    ∃ F : SobolevGaugeGroup B₂ m →G SobolevGaugeGroup B₁ m, ∀ g, (F g).val = r.u * (g.val ∘ r.f) * r.u⁻¹ := by
  let raw (g : SobolevGaugeGroup B₂ m) := r.u * (g.val ∘ r.f) * r.u⁻¹
  have hrot (g) (p) : SpinGaugeGroup.rot (raw g p) = 1 := by
    simp only [raw, Pi.mul_apply, Pi.inv_apply, Function.comp_apply,
      map_mul, map_inv, g.rot, mul_one, mul_inv_cancel]
  have mix (g) (p) : B₁.MixedMap B₁ ⊤ m raw g p := by
    have hv : B₂.MixedMap B₂ ⊤ m SobolevGaugeGroup.val g (r.f p) :=
      SobolevGaugeGroup.smoothWithin_iff_hMixW.mp smoothWithin_id (r.f p)
    have hu : (B₂.pull r.f).MixedMap B₁ ⊤ m (fun _ => r.u) g p :=
      Bundle.SmoothBundleMapAt.mixedMapWithin (hr.hsm p)
    exact (hu.mul (hv.pull (hr.sm p) (hr.bij p).surjective)).mul hu.inv

  let F (g : SobolevGaugeGroup B₂ m) := SobolevGaugeGroup.pack B₁ m (raw g)
  have lift (g) := (SobolevGaugeGroup.hMixW_iff B₁ m (.of_forall hrot)).mp (mix g)
  have smooth : Smooth ⊤ F := fun g => (lift g).2
  have val (g) : (F g).val = raw g :=
    SobolevGaugeGroup.val_pack ((lift g).1.self_of_nhdsWithin (Set.mem_insert _ _))

  have mul (g h) : F (g * h) = F g * F h := by
    apply SobolevGaugeGroup.val_injective
    rw [SobolevGaugeGroup.val_mul, val, val, val]
    funext p
    exact map_mul (SmoothGroupHom.conj (r.u p)) (g (r.f p)) (h (r.f p))
  exact ⟨⟨MonoidHom.mk' F mul, smooth⟩, val⟩

theorem Regular.pullbackGauge_val (hr : r.Regular) (m : ℕ) [HighOrder m] (g : SobolevGaugeGroup B₂ m) :
    (r.pullbackGauge m g).val = r.u * (g.val ∘ r.f) * r.u⁻¹ :=
  Classical.epsilon_spec (exists_pullbackGauge hr m) g

theorem Regular.dLie_pullbackGauge_val (hr : r.Regular) (m : ℕ) [HighOrder m]
    (ξ : B₂.gaugeAlgebraBundle.SobolevSections m) :
    HilbertSections.val ((r.pullbackGauge m).dLie ξ) = fun p => SpinGaugeGroup.adGauge (r.u p) (ξ (r.f p)) := by
  funext p
  -- Differentiate the intertwining relation for evaluation.
  have he : (SobolevGaugeGroup.eval p).comp (r.pullbackGauge m) =
      (SmoothGroupHom.conj (r.u p)).comp (SobolevGaugeGroup.eval (r.f p)) :=
    SmoothGroupHom.ext fun g => congrFun (Regular.pullbackGauge_val hr m g) p
  have hd := congrArg (fun f => SmoothGroupHom.dLie f ξ) he
  rw [SmoothGroupHom.dLie_comp, SmoothGroupHom.dLie_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, SobolevGaugeGroup.dLie_eval, SobolevGaugeGroup.dLie_eval, SmoothGroupHom.dLie_conj] at hd
  have proj := (congrArg SpinGaugeGroup.adj.dLie hd).trans (SpinGaugeGroup.adj.dLie_Ad (r.u p) _)
  rw [SpinGaugeGroup.dLie_adj] at proj
  exact proj

/-! ## Compatibility -/

private lemma pullbackGauge_relation (hr : r.Regular) {m : ℕ} [HighOrder m]
    (g : SobolevGaugeGroup B₂ m) :
    (r.pullbackGauge m g).val * r.u = r.u * (g.val ∘ r.f) := by
  rw [Regular.pullbackGauge_val hr, inv_mul_cancel_right]

theorem Regular.pullbackOutput_lin (hr : r.Regular) (m : ℕ) [HighOrder m]
    (g : SobolevGaugeGroup B₂ (m+2)) (y : OutputSpace B₂ m) :
    r.pullbackOutput m ((outputRepresentation B₂ m).lin g y) =
      (outputRepresentation B₁ m).lin (r.pullbackGauge (m+2) g) (r.pullbackOutput m y) := by
  apply HilbertSections.val_injective
  rw [Regular.pullbackOutput_val hr, outputRepresentation_lin, outputRepresentation_lin, Regular.pullbackOutput_val hr, ← Output.act_mul,
    pullbackGauge_relation hr, Output.act_mul]
  rfl

include E₁ in
private lemma gauge_smoothBundleMap {m : ℕ} [HighOrder m] (g : SobolevGaugeGroup B₁ m) :
    B₁.SmoothBundleMap B₁ 1 g.val :=
  g.hSm (k := 1) (le_trans (by decide) (high_order _))

theorem Regular.pullbackConfig_act (hr : r.Regular) (m : ℕ) [HighOrder m]
    (g : SobolevGaugeGroup B₂ (m+1)) (x : ConfigurationSpace B₂ m) :
    r.pullbackConfig m ((configurationAction B₂ m).act g x) =
      (configurationAction B₁ m).act (r.pullbackGauge (m+1) g) (r.pullbackConfig m x) := by
  apply config_injective
  rw [Regular.config_pullbackConfig hr, config_configurationAction_act, config_configurationAction_act, Regular.config_pullbackConfig hr]
  have hf : Smooth 1 r.f := hr.sm.of_le le_top
  have hB : (B₂.pull r.f).Regular 1 := (pull_bundle_good hr).of_le le_top
  have hC : B₁.Regular 1 := (bundle_good B₁).of_le le_top
  have hu : (B₂.pull r.f).SmoothBundleMap B₁ 1 r.u := hr.hsm.of_le le_top
  rw [Bundle.pull_act hf (gauge_smoothBundleMap g),
    ← Bundle.act_mul hB hB hC ((gauge_smoothBundleMap g).pull hf) hu,
    ← Bundle.act_mul hB hC hC hu (gauge_smoothBundleMap _), pullbackGauge_relation hr]

theorem Regular.Q_pullbackConfig (hr : r.Regular) (hf : r.Fits q₁ q₂)
    (hq : q₂.RegularBackground B₂.rotationBundle)
    (m : ℕ) [HighOrder m] (x : ConfigurationSpace B₂ (m+1)) :
    monopoleMap B₁ q₁ m (r.pullbackConfig (m+1) x) = r.pullbackOutput m (monopoleMap B₂ q₂ m x) := by
  apply HilbertSections.val_injective
  rw [Q_val B₁ m (Regular.good hr hf hq), Regular.pullbackOutput_val hr, Q_val B₂ m hq, Regular.config_pullbackConfig hr]
  have he : q₁ = (q₂.pull r.f).frame (B₂.pull r.f).rotationBundle B₁.rotationBundle (SpinGaugeGroup.rot ∘ r.u) := hf
  have hq' : (q₂.pull r.f).RegularBackground (B₂.pull r.f).rotationBundle := good_pull hr hq
  rw [he]
  have hx : B₂.SmoothConfig 1 (configuration x) := fun p => Bundle.SmoothConfigWithin.of_le (xSm_cfg x p) (by decide)
  have hx' := hx.pull (hr.sm.of_le le_top) ((bundle_good B₂).of_le le_top)
  trans Output.act r.u ((q₂.pull r.f).operator (B₂.pull r.f) (Configuration.pull r.f (configuration x)))
  · exact Equation.operator_frame hq' ((pull_bundle_good hr).of_le le_top)
      ((bundle_good B₁).of_le le_top) (hr.hsm.of_le le_top) hx'
  rw [Equation.operator_pull (hr.sm.of_le le_top) (diff_inv hr)
    ((bundle_good B₂).of_le le_top) hx]

/-! ## Composition -/

sobModels X₃ E₃
variable [CompactSpace X₃]
variable {B₃ : Bundle X₃ SpinGaugeGroup} [Fact (B₃.Regular ⊤)]
variable {s : Restriction B₂ B₃}
variable {q₃ : Equation X₃}

omit [FiniteDimensional ℝ E₁] [DimensionLEFour E₁] [T2Space X₁] [SecondCountableTopology X₁]
    [LocallyCompactSpace X₁] [Unparameterized X₁] [FiniteDimensional ℝ E₂] [DimensionLEFour E₂] [T2Space X₂]
    [SecondCountableTopology X₂] [LocallyCompactSpace X₂] [Unparameterized X₂] [CompactSpace X₁]
    [CompactSpace X₂] [Fact (B₁.Regular ⊤)] [Fact (B₂.Regular ⊤)] [FiniteDimensional ℝ E₃] [DimensionLEFour E₃]
    [T2Space X₃] [SecondCountableTopology X₃] [LocallyCompactSpace X₃] [Unparameterized X₃] [CompactSpace
    X₃] [Fact (B₃.Regular ⊤)] in
theorem Regular.comp (hs : s.Regular) (hr : r.Regular) : (s.comp r).Regular where
  sm := hs.sm.comp hr.sm
  bij x := by
    change Function.Bijective (diff (s.f ∘ r.f) x)
    rw [diff_comp (hs.sm.of_le le_top _) (hr.sm.of_le le_top _)]
    exact (hs.bij _).comp (hr.bij x)
  hsm := hr.hsm.mul (hs.hsm.pull hr.sm)

omit [FiniteDimensional ℝ E₁] [DimensionLEFour E₁] [T2Space X₁] [SecondCountableTopology X₁]
    [LocallyCompactSpace X₁] [Unparameterized X₁] [FiniteDimensional ℝ E₂] [DimensionLEFour E₂] [T2Space X₂]
    [SecondCountableTopology X₂] [LocallyCompactSpace X₂] [Unparameterized X₂] [CompactSpace X₁]
    [CompactSpace X₂] [FiniteDimensional ℝ E₃] [DimensionLEFour E₃] [T2Space X₃] [SecondCountableTopology
    X₃] [LocallyCompactSpace X₃] [Unparameterized X₃] [CompactSpace X₃] in
theorem Regular.fits_comp (hs : s.Regular) (hr : r.Regular)
    (hs' : s.Fits q₂ q₃) (hr' : r.Fits q₁ q₂) :
    (s.comp r).Fits q₁ q₃ := by
  have hs1 : Smooth 1 s.f := hs.sm.of_le le_top
  have hr1 : Smooth 1 r.f := hr.sm.of_le le_top
  have hu : SpinGaugeGroup.rot ∘ (s.comp r).u =
      (SpinGaugeGroup.rot ∘ r.u) * ((SpinGaugeGroup.rot ∘ s.u) ∘ r.f) :=
    funext fun x => map_mul SpinGaugeGroup.rot (r.u x) (s.u (r.f x))
  unfold Fits at *
  rw [hr', hs', Equation.pull_frame hr1 ((rot_smoothBundleMap hs).of_le le_top), hu]
  rw [show (s.comp r).f = s.f ∘ r.f from rfl, Equation.pull_comp hs1 hr1]
  exact (Equation.frame_mul
    ((((rot_good B₃).pull hs.sm).pull hr.sm).of_le le_top)
    (((rot_good B₂).pull hr.sm).of_le le_top) ((rot_good B₁).of_le le_top)
    (((rot_smoothBundleMap hs).pull hr.sm).of_le le_top)
    ((rot_smoothBundleMap hr).of_le le_top) _).symm

theorem Regular.pullbackConfig_comp (hs : s.Regular) (hr : r.Regular) (m : ℕ) [HighOrder m] :
    (s.comp r).pullbackConfig m = (r.pullbackConfig m).comp (s.pullbackConfig m) := by
  apply ContinuousAffineMap.ext; intro x
  apply config_injective
  rw [Regular.config_pullbackConfig (Regular.comp hs hr), ContinuousAffineMap.comp_apply, Regular.config_pullbackConfig hr,
    Regular.config_pullbackConfig hs]
  have hr1 : Smooth 1 r.f := hr.sm.of_le le_top
  rw [Bundle.pull_act hr1 (hs.hsm.of_le le_top)]
  rw [show (s.comp r).f = s.f ∘ r.f from rfl]
  rw [Configuration.pull_comp (hs.sm.of_le le_top) hr1]
  exact Bundle.act_mul
    (((pull_bundle_good hs).pull hr.sm).of_le le_top)
    ((pull_bundle_good hr).of_le le_top) ((bundle_good B₁).of_le le_top)
    ((hs.hsm.pull hr.sm).of_le le_top) (hr.hsm.of_le le_top) _

theorem Regular.pullbackOutput_comp (hs : s.Regular) (hr : r.Regular) (m : ℕ) [HighOrder m] :
    (s.comp r).pullbackOutput m = (r.pullbackOutput m).comp (s.pullbackOutput m) := by
  apply ContinuousLinearMap.ext; intro y
  apply HilbertSections.val_injective
  rw [Regular.pullbackOutput_val (Regular.comp hs hr), ContinuousLinearMap.comp_apply, Regular.pullbackOutput_val hr, Regular.pullbackOutput_val hs]
  exact Output.act_mul r.u (s.u ∘ r.f) _

theorem Regular.pullbackGauge_comp (hs : s.Regular) (hr : r.Regular) (m : ℕ) [HighOrder m] :
    (s.comp r).pullbackGauge m = (r.pullbackGauge m).comp (s.pullbackGauge m) := by
  apply SmoothGroupHom.ext; intro g
  apply SobolevGaugeGroup.val_injective
  rw [Regular.pullbackGauge_val (Regular.comp hs hr), SmoothGroupHom.comp_apply, Regular.pullbackGauge_val hr, Regular.pullbackGauge_val hs]
  funext p
  simp only [Restriction.comp, Pi.mul_apply, Pi.inv_apply, Function.comp_apply,
    mul_inv_rev, mul_assoc]

end

/-! ## Vertical maps and identity -/

sobModels X E
variable [CompactSpace X]
variable {B₁ B₂ : Bundle X SpinGaugeGroup}
  [Fact (B₁.Regular ⊤)] [Fact (B₂.Regular ⊤)]
variable {u : X → SpinGaugeGroup}

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [CompactSpace X] [Fact (B₁.Regular ⊤)] [Fact (B₂.Regular ⊤)] in
theorem ok_vertical (hu : B₂.SmoothBundleMap B₁ ⊤ u) :
    (vertical B₁ B₂ u).Regular where
  sm := smooth_id
  bij x := by
    change Function.Bijective (diff _root_.id x)
    rw [diff_id]
    exact Function.bijective_id
  hsm := hu

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [CompactSpace X] [Fact (B₁.Regular ⊤)] [Fact (B₂.Regular ⊤)] in
theorem fits_vertical (hu : B₂.Gauge B₁ ⊤ u) (he : B₂.rotationBundle = B₁.rotationBundle)
    (q : Equation X) :
    (vertical B₁ B₂ u).Fits q q := by
  change q = (q.pull _root_.id).frame B₂.rotationBundle B₁.rotationBundle (SpinGaugeGroup.rot ∘ u)
  rw [Equation.pull_id, he, show SpinGaugeGroup.rot ∘ u = 1 from funext hu.rotationBundle, Equation.frame_one]

theorem config_pullbackConfig_vertical (hu : B₂.SmoothBundleMap B₁ ⊤ u) (m : ℕ) [HighOrder m]
    (x : ConfigurationSpace B₂ m) :
    configuration ((vertical B₁ B₂ u).pullbackConfig m x) = B₂.act B₁ u (configuration x) := by
  rw [Regular.config_pullbackConfig (ok_vertical hu)]
  change B₂.act B₁ u (Configuration.pull _root_.id _) = _
  rw [Configuration.pull_id]

variable (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)]
include E

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [CompactSpace X] [Fact (B.Regular ⊤)] in
theorem ok_id : (Restriction.id B).Regular :=
  ok_vertical Bundle.smoothBundleMap_one

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [CompactSpace X] [Fact (B.Regular ⊤)] in
theorem fits_id (q : Equation X) : (Restriction.id B).Fits q q :=
  fits_vertical ⟨Bundle.smoothBundleMap_one, fun _ => map_one SpinGaugeGroup.rot⟩ rfl q

theorem pullbackConfig_id (m : ℕ) [HighOrder m] :
    (Restriction.id B).pullbackConfig m = ContinuousAffineMap.id ℝ (ConfigurationSpace B m) := by
  apply ContinuousAffineMap.ext; intro x
  exact config_injective ((config_pullbackConfig_vertical Bundle.smoothBundleMap_one m x).trans (Bundle.act_one B _))

theorem pullbackOutput_id (m : ℕ) [HighOrder m] :
    (Restriction.id B).pullbackOutput m = ContinuousLinearMap.id ℝ (OutputSpace B m) := by
  apply ContinuousLinearMap.ext; intro y
  exact HilbertSections.val_injective ((Regular.pullbackOutput_val (ok_id B) m y).trans (Output.act_one y.val))

theorem pullbackGauge_id (m : ℕ) [HighOrder m] :
    (Restriction.id B).pullbackGauge m = SmoothGroupHom.id (SobolevGaugeGroup B m) := by
  apply SmoothGroupHom.ext; intro g
  apply SobolevGaugeGroup.val_injective
  rw [Regular.pullbackGauge_val (ok_id B)]
  change 1 * g.val * 1⁻¹ = g.val
  rw [one_mul, inv_one, mul_one]

end Yamabe.Gauge.Restriction

end

end OAI
