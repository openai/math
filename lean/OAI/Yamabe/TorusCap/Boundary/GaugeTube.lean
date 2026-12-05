module

public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.TorusCap.Boundary.GaugeTubeDefinitions
public import OAI.Yamabe.TorusCap.Boundary.GaugeOnCylinder
public import OAI.Yamabe.Manifolds.InfinitesimalAction
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.GaugeDifferential
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.FiniteProducts

namespace OAI

set_option maxSynthPendingDepth 8

/-! Gauge actions, actual and infinitesimal, commute with passage to tube coordinates. -/

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Manifolds Monopole

variable {X : Type} {t : Tube X Tor3} {B C : FramedBundle X Tor3 SpinGaugeGroup}

lemma cutH_self (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup) :
    cutH t B B = gaugeLocal t B :=
  rfl

lemma cutH_rot (he : B.rotationBundle = C.rotationBundle) {g : X → SpinGaugeGroup} {z : Cyl}
    (hr : SpinGaugeGroup.rot (g (t z)) = 1) :
    SpinGaugeGroup.rot (cutH t B C g z) = 1 := by
  rw [cutH, map_mul, map_mul, hr, mul_one, map_inv,
    ← B.frame_rotationBundle, ← C.frame_rotationBundle, he, inv_mul_cancel]

lemma uncutH_rot (he : B.rotationBundle = C.rotationBundle) {k : Cyl → SpinGaugeGroup} {x : X}
    (hr : SpinGaugeGroup.rot (k (t.inv x)) = 1) :
    SpinGaugeGroup.rot (uncutH t B C k x) = 1 := by
  rw [uncutH, map_mul, map_mul, hr, mul_one, map_inv,
    ← B.frame_rotationBundle, ← C.frame_rotationBundle, he, mul_inv_cancel]

variable {E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
variable (ht : t.Regular) (hB : B.Compatible t) (hC : C.Compatible t)
include ht hB

lemma smoothOn_gaugeLocal {n g} (hg : B.bundle.SmoothBundleMap B.bundle n g) :
    SmoothOn n (gaugeLocal t B g) t.domain :=
  smoothOn_cutH ht hB hB hg

private lemma good_pull {z} (hz : z ∈ t.domain) :
    (B.bundle.pull t.embedding).RegularWithin 1 t.domain z :=
  (hB.regular_bundle.pull_smoothOn ht.smoothOn z hz).of_le le_top

omit ht in
private lemma hw_fr_inv {z} (hz : z ∈ t.domain) :
    (B.bundle.pull t.embedding).SmoothBundleMapWithin 1 1 B.frame⁻¹ t.domain z :=
  (hB.smooth_frame z hz).smoothBundleMapWithin.inv.of_le le_top

omit [FiniteDimensional ℝ E] in
lemma variationLocal_dact {ξ : X → GaugeAlgebra} {z : Cyl} (hz : z ∈ t.domain)
    (hξ : B.bundle.gaugeAlgebraBundle.SmoothSectionAt 1 ξ (t z)) (c : Configuration X) :
    variationLocal t B (B.bundle.actionDerivative ξ c) z =
    pack ((1 : Bundle Cyl SpinGaugeGroup).actionDerivativeWithin (lieLocal t B ξ) (cutConfig t B c) t.domain z) := by
  -- Compare infinitesimal actions by pullback then frame change.
  rw [variationLocal, Function.comp_apply, cutVar, cutConfig]
  apply congrArg pack
  have e : lieLocal t B ξ = fun y => SpinGaugeGroup.adGauge (B.frame⁻¹ y) ((ξ ∘ t.embedding) y) := by
    funext y
    rw [Pi.inv_apply, map_inv]
    rfl
  have hf : SmoothWithin 1 t.embedding t.domain z := (ht.smoothOn z hz).of_le le_top
  rw [e, Bundle.actionDerivativeWithin_actWithin hz t.uniqueDiffOnLeaves_domain (good_pull ht hB hz) Bundle.regularWithin_one
    (hw_fr_inv hB hz) (show (B.bundle.pull t.embedding).gaugeAlgebraBundle.SmoothSectionWithin 1 (ξ ∘ t.embedding) t.domain z from hξ.pull_smoothWithin hf)]
  exact congrArg (SpinGaugeGroup.cfgAct Cyl (B.frame⁻¹ z))
    (Bundle.actionDerivativeWithin_pullWithin hz t.uniqueDiffOnLeaves_domain uniqueDiffOnLeaves_univ hf (Set.mapsTo_univ ..) hξ).symm

include hC

omit [FiniteDimensional ℝ E] in
lemma cutConfig_act {g : X → SpinGaugeGroup} {z : Cyl} (hz : z ∈ t.domain)
    (hg : B.bundle.SmoothBundleMapAt C.bundle 1 g (t z)) (c : Configuration X) :
    cutConfig t C (B.bundle.act C.bundle g c) z =
    (1 : Bundle Cyl SpinGaugeGroup).actWithin 1 (cutH t B C g) (cutConfig t B c) t.domain z := by
  have hf : SmoothWithin 1 t.embedding t.domain z := (ht.smoothOn z hz).of_le le_top
  rw [cutConfig, cutConfig]
  -- Pull action back
  refine (Bundle.actWithin_congr hz Filter.EventuallyEq.rfl
    (Bundle.pullWithin_actWithin hz t.uniqueDiffOnLeaves_domain uniqueDiffOnLeaves_univ hf (Set.mapsTo_univ ..) hg c)).trans ?_

  -- Commute the change of frames
  have hcut : Bundle.SmoothBundleMapWithin 1 1 1 (cutH t B C g) t.domain z := by
    rw [Bundle.smoothBundleMapWithin_one_left, Bundle.smoothFrameWithin_one]
    exact (smoothWithinAt_cutH_iff ht hB hC _ _ hz).mpr hg
  have square : cutH t B C g * B.frame⁻¹ = C.frame⁻¹ * (g ∘ t.embedding) :=
    mul_inv_cancel_right (C.frame⁻¹ * (g ∘ t.embedding)) B.frame
  have hpb := good_pull ht hB hz
  rw [← Bundle.actWithin_mul hz t.uniqueDiffOnLeaves_domain hpb (good_pull ht hC hz) Bundle.regularWithin_one
        (hg.pull_smoothWithin hf) (hw_fr_inv hC hz),
      ← Bundle.actWithin_mul hz t.uniqueDiffOnLeaves_domain hpb Bundle.regularWithin_one Bundle.regularWithin_one (hw_fr_inv hB hz) hcut,
      square]

omit [FiniteDimensional ℝ E] in
lemma configurationPointwiseTrace_act (he : B.rotationBundle = C.rotationBundle)
    {g : X → SpinGaugeGroup}
    (hg : B.bundle.SmoothBundleMap C.bundle 1 g) (hr : ∀ x, SpinGaugeGroup.rot (g x) = 1) (c : Configuration X) :
    configurationPointwiseTrace t C (B.bundle.act C.bundle g c) =
    onGauge (fun y => SpinGaugeGroup.vert (cutH t B C g (0, y))) (configurationPointwiseTrace t B c) := by
  funext y
  rw [configurationPointwiseTrace, configurationLocal, Function.comp_apply,
    cutConfig_act ht hB hC (t.centralSlice_domain y) (hg _)]
  exact tan_pack_actW t.uniqueDiffOnLeaves_domain (smoothOn_cutH ht hB hC hg)
    (fun z _ => cutH_rot he (hr _)) (cutConfig t B c) t.centralSlice_domain y

end Yamabe.TorusCap.Boundary.Collar

end
end
end OAI
