module

public import OAI.Yamabe.TorusCap.Boundary.CollarCutDefinitions
public import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation
public import OAI.Yamabe.Monopole.Linearization
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.TorusCap.Boundary.CollarCompatibility
import OAI.Yamabe.Monopole.OperatorNaturality
import OAI.Yamabe.Monopole.LinearizationNaturality
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.TorusFlat
import OAI.Yamabe.Monopole.SpinGaugeAdjoint

namespace OAI

set_option autoImplicit false
public section

noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open RestrictionCalculus
open Yamabe.Manifolds Yamabe.Monopole

open Set

venues X EX
include EX

variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {n : ℕ∞} {q : Equation X}
variable {z v : Configuration X} {Z : Configuration Cyl} {p : Cyl}

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem cutConfig_add (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)
    (z v : Configuration X) :
    cutConfig t B (z + v) = cutConfig t B z + cutVar t B v :=
  by rw [cutConfig, Configuration.pullW_add, Bundle.actWithin_add]; rfl

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem configurationLocal_add (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)
    (z v : Configuration X) :
    configurationLocal t B (z + v) = configurationLocal t B z + variationLocal t B v := by
  funext p
  simp only [configurationLocal, variationLocal, cutConfig_add, Function.comp_apply, Pi.add_apply, map_add]

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem cutConfig_congr (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)
    (h : z (t p) = v (t p)) :
    cutConfig t B z p = cutConfig t B v p :=
  Bundle.actWithin_inj.mpr (Configuration.pullW_eq _ _ h)

variable (ht : t.Regular) (hB : B.Compatible t)
include ht hB

private abbrev back (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup) :=
  passX B.bundle 1 t.inv (B.frame ∘ t.inv) t.range

-- Our public uncut uses unrestricted derivatives; these give the
-- within-range derivatives since the range is open.
omit hB [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
private lemma uncut_back (Z : Configuration Cyl) :
    EqOn (uncutConfig t B Z) (back t B Z) t.range := by
  intro x hx
  symm
  exact (Bundle.actWithin_of_mem (ht.mem_nhds hx)).trans
    (Bundle.actWithin_inj.mpr (Configuration.pullW_of_mem (ht.mem_nhds hx) Z))

section

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]

private lemma roundDegreeTriangle (z : Configuration X) :
    EqOn (back t B (cutConfig t B z)) z t.range := by
  have fwd := passCut' ht hB
  have rev := passBack ht hB
  have ef : EqOn (t.embedding ∘ t.inv) id t.range := fun _ hx => t.embedding_inv hx
  have ea : EqOn ((B.frame ∘ t.inv) * (B.frame⁻¹ ∘ t.inv)) 1 t.range := by
    intro x _
    exact mul_inv_cancel _
  exact (rev.passX_comp fwd z).trans <|
    (passX_congr ef ea z).trans (passX_id rev.uds z)

theorem cutConfig_uncutConfig (Z : Configuration Cyl) :
    EqOn (cutConfig t B (uncutConfig t B Z)) Z t.domain := by
  have fwd := passCut' ht hB
  have rev := passBack ht hB
  have ef : EqOn (t.inv ∘ t.embedding) id t.domain := fun _ hp => t.inv_embedding hp
  have ea : EqOn (B.frame⁻¹ * ((B.frame ∘ t.inv) ∘ t.embedding)) 1 t.domain := by
    intro p hp
    simp [t.inv_embedding hp]
  have rt := (fwd.passX_comp rev Z).trans <|
    (passX_congr ef ea Z).trans (passX_id fwd.uds Z)
  intro p hp
  exact (cutConfig_congr t B (uncut_back ht Z (t.mapsTo hp))).trans (rt hp)

theorem uncutConfig_cutConfig (z : Configuration X) :
    EqOn (uncutConfig t B (cutConfig t B z)) z t.range :=
  (uncut_back ht _).trans (roundDegreeTriangle ht hB z)

theorem cutConfig_eq_iff (hp : p ∈ t.domain) :
    cutConfig t B z p = cutConfig t B v p ↔ z (t p) = v (t p) := by
  refine ⟨fun e => ?_, cutConfig_congr t B⟩
  rw [← roundDegreeTriangle ht hB z (t.mapsTo hp), ← roundDegreeTriangle ht hB v (t.mapsTo hp)]
  refine Bundle.actWithin_inj.mpr (Configuration.pullW_eq _ _ ?_)
  rwa [t.inv_embedding hp]

theorem xw_cutConfig_iff (hp : p ∈ t.domain) :
    (1 : Bundle Cyl SpinGaugeGroup).SmoothConfigWithin n (cutConfig t B z) t.domain p ↔ B.bundle.SmoothConfigAt n z (t p) := by
  refine ⟨fun h => ?_, (passCut ht hB).xw hp⟩
  have hx := t.mapsTo hp
  have h' := (passBack ht hB).xw (z := cutConfig t B z) (n := n) hx (by rwa [t.inv_embedding hp])
  exact (h'.congr_of_eventuallyEq hx
    (roundDegreeTriangle ht hB z).symm.eventuallyEq_nhdsWithin).smoothConfigAt (ht.mem_nhds hx)

theorem smoothWithinAt_configurationLocal_iff (hp : p ∈ t.domain) :
    SmoothWithin n (configurationLocal t B z) t.domain p ↔ B.bundle.SmoothConfigAt n z (t p) := by
  rw [← xw_cutConfig_iff ht hB hp, Bundle.smoothConfigWithin_one_iff (tangentBundle_flat Cyl)]
  refine ⟨fun h => ?_, fun h => h.clm pack.toContinuousLinearMap⟩
  simpa only [configurationLocal, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    pack.symm_apply_apply] using (h.clm pack.symm.toContinuousLinearMap)

theorem xo_cutConfig (hz : B.bundle.SmoothConfig n z) :
    (1 : Bundle Cyl SpinGaugeGroup).SmoothConfigOn n (cutConfig t B z) t.domain :=
  fun _ hp => (xw_cutConfig_iff ht hB hp).mpr (hz _)

theorem smoothOn_configurationLocal (hz : B.bundle.SmoothConfig n z) : SmoothOn n
    (configurationLocal t B z) t.domain :=
  fun _ hp => (smoothWithinAt_configurationLocal_iff ht hB hp).mpr (hz _)

theorem vo_cutVar (hv : B.bundle.configDifferences.SmoothSection n v) :
    (1 : Bundle Cyl SpinGaugeGroup).configDifferences.SmoothSectionOn n (cutVar t B v) t.domain := by
  intro p hp
  have h := passCut ht hB
  exact ((hv (t p)).configDifferences_pullWithin hp h.uds ((h.so _ hp).of_le le_top) h.maps).linAct
    ((h.hom _ hp).of_le le_top)

theorem smoothOn_variationLocal (hv : B.bundle.configDifferences.SmoothSection n v) : SmoothOn n
    (variationLocal t B v) t.domain := by
  have h := vo_cutVar ht hB hv
  rw [Bundle.configDifferences_one (tangentBundle_flat Cyl), Bundle.smoothSectionOn_one] at h
  exact h.clm pack.toContinuousLinearMap

end

omit [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [Model X EX]
    [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] EX in
theorem smoothOn_outputLocal {f : Output X} (hf : B.bundle.equationTarget.SmoothSection n f) :
    SmoothOn n (outputLocal t B f) t.domain := by
  -- The output bundle pulls along base maps only.
  let e := B.bundle.equationTarget
  have hp : (e.pull t.embedding).SmoothSectionOn n (f ∘ t.embedding) t.domain :=
    hf.smoothSectionOn.pull (ht.smoothOn.of_le le_top) (mapsTo_univ ..)
  have h := (hp.coord ((hB.smooth_frame.push SpinGaugeGroup.out).of_le le_top)).clm packOut.toContinuousLinearMap
  refine h.congr ?_
  intro p _
  change packOut (SpinGaugeGroup.out ((B.frame p)⁻¹) _) = _
  rw [map_inv]
  rfl

omit [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [Model X EX]
    [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] EX in
theorem smoothOn_lieLocal {ξ : X → GaugeAlgebra}
    (hξ : B.bundle.gaugeAlgebraBundle.SmoothSection n ξ) : SmoothOn n (lieLocal t B ξ) t.domain :=
  (hξ.smoothSectionOn.pull (ht.smoothOn.of_le le_top) (mapsTo_univ ..)).coord
    ((hB.smooth_frame.push SpinGaugeGroup.adGauge).of_le le_top)

omit ht hB

omit [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace X]
    [Space X] [Model X EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] EX in
theorem gaugeLocal_mul (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)
    (u v : X → SpinGaugeGroup) :
    gaugeLocal t B (u * v) = gaugeLocal t B u * gaugeLocal t B v := by
  funext p
  simp [gaugeLocal, mul_assoc]

omit [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace X]
    [Space X] [Model X EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] EX in
theorem gaugeLocal_exp (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup)
    (ξ : X → GaugeAlgebra) :
    gaugeLocal t B (fun x => Lie.exp SpinGaugeGroup (0, ξ x)) =
      (fun p => Lie.exp SpinGaugeGroup (0, lieLocal t B ξ p)) := by
  funext p
  have h := Lie.exp_Ad SpinGaugeGroup ((B.frame p)⁻¹) (0, ξ (t p))
  rw [inv_inv] at h
  refine h.symm.trans (congrArg (Lie.exp SpinGaugeGroup) ?_)
  rw [SpinGaugeGroup.lie_Ad, map_inv SpinGaugeGroup.adGauge]
  dsimp only
  rw [map_zero]
  rfl

namespace CollarCompatible

section

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ EX]

private theorem cov_both (h : CollarCompatible t B q) (hz : B.bundle.SmoothConfig 1 z)
    (hv : B.bundle.configDifferences.SmoothSection 1 v) (hp : p ∈ t.domain) :
    packOut (cylinderEquation.operatorWithin 1 (cutConfig t B z) t.domain p) = outputLocal t B (q.operator B.bundle z) p ∧
    packOut (cylinderEquation.linearizationWithin 1 (cutConfig t B z) (cutVar t B v) t.domain p) =
      outputLocal t B (q.linearization B.bundle z v) p := by
  let q₁ := q.pullW t.embedding t.domain
  let B₁ := B.bundle.pull t.embedding
  have hw : cylinderEquation.AgreesOn
      (q₁.frameW B₁.rotationBundle (1 : Bundle Cyl SpinGaugeGroup).rotationBundle (SpinGaugeGroup.rot ∘ B.frame⁻¹) t.domain) t.domain := by
    have he : SpinGaugeGroup.rot ∘ B.frame⁻¹ = B.rotationBundle.frame⁻¹ := funext fun _ => map_inv _ _
    rw [he, Bundle.rotationBundle_one]
    exact Equation.AgreesOn.symm h.equation_on_collar
  -- At source
  have k := passCut h.tube h.bundle
  have hs := (k.so p hp).of_le (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hi := h.tube.invertible hp
  have hr := h.validEquation.prescription.eqv (t p) trivial
  have he : DifferentiableAt ℝ (q.prescription (t p)) (z.v (t p)) :=
    (h.validEquation.prescription.fiber_smooth (mem_univ (t p))).contDiff.differentiable (by simp) _
  have hb := k.source _ (k.maps hp)
  -- After pullback
  have hz₁ := (hz (t p)).pullWithin hp k.uds k.udt hs k.maps (hb.of_le le_top)
  have hv₁ := (hv (t p)).configDifferences_pullWithin hp k.uds hs k.maps
  have hb₁ := (k.source_pull p hp).of_le (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hc := (k.dst p hp).of_le (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hk := (k.hom p hp).of_le (show (2 : ℕ∞) ≤ ⊤ from le_top)
  constructor
  · have ep := Equation.operatorWithin_pullW (q := q) hp k.uds k.udt hs k.maps hi (hb.of_le le_top) (hz _)
    have eg := Equation.operatorWithin_gaugeW (q := q₁) (r := cylinderEquation) (k := B.frame⁻¹) hp k.uds
      (hw.theta hp) (hw.alpha hp) hr hb₁ hc hk (hw.prescription hp) hz₁
    exact congrArg packOut (eg.trans (congrArg (SpinGaugeGroup.out _) ep))
  · have ep := Equation.linearizationWithin_pullW (q := q) hp k.uds k.udt hs k.maps hi he
      (hb.of_le le_top) (hz _) (hv _)
    have eg := Equation.linearizationWithin_gaugeW (q := q₁) (r := cylinderEquation) (k := B.frame⁻¹)
      (z := Configuration.pullW t.embedding z t.domain) hp k.uds
      (hw.theta hp) (hw.alpha hp) (hw.prescription hp) hr he hb₁ hc hk hz₁ hv₁
    exact congrArg packOut (eg.trans (congrArg (SpinGaugeGroup.out _) ep))

theorem operatorWithin_cutConfig (h : CollarCompatible t B q) (hz : B.bundle.SmoothConfig 1 z)
    (hp : p ∈ t.domain) :
    packOut (cylinderEquation.operatorWithin 1 (cutConfig t B z) t.domain p) = outputLocal t B (q.operator B.bundle z) p := by
  exact (cov_both h hz (v := 0) Bundle.smoothSection_zero hp).1

theorem operatorWithin_cutConfig_zero_iff (h : CollarCompatible t B q)
    (hz : B.bundle.SmoothConfig 1 z) (hp : p ∈ t.domain) :
    cylinderEquation.operatorWithin 1 (cutConfig t B z) t.domain p = 0 ↔ q.operator B.bundle z (t p) = 0 := by
  rw [← map_eq_zero_iff packOut packOut.injective, operatorWithin_cutConfig h hz hp]
  change packOut (SpinGaugeGroup.out _ _) = 0 ↔ _
  rw [map_eq_zero_iff _ packOut.injective, map_eq_zero_iff _ (SpinGaugeGroup.out _).injective]
  rfl

theorem operatorWithin_cutConfig_zero (h : CollarCompatible t B q)
    (hz : B.bundle.SmoothConfig 1 z) (hop : q.operator B.bundle z = 0) :
    EqOn (cylinderEquation.operatorWithin 1 (cutConfig t B z) t.domain) 0 t.domain :=
  fun _ hp => (operatorWithin_cutConfig_zero_iff h hz hp).mpr (congrFun hop _)

theorem linW_cutConfig (h : CollarCompatible t B q) (hz : B.bundle.SmoothConfig 1 z)
    (hv : B.bundle.configDifferences.SmoothSection 1 v) (hp : p ∈ t.domain) :
    packOut (cylinderEquation.linearizationWithin 1 (cutConfig t B z) (cutVar t B v) t.domain p) =
      outputLocal t B (q.linearization B.bundle z v) p := by
  exact (cov_both h hz hv hp).2

end

end CollarCompatible

end Yamabe.TorusCap.Boundary.Collar

end
end
end OAI
