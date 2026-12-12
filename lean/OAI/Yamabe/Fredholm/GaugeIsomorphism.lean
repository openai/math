module

public import OAI.Yamabe.Fredholm.ClosedEquations
public import OAI.Yamabe.Degree.EquationIsomorphism
public import OAI.Yamabe.Monopole.EquationPullbackDef
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Fredholm.RestrictedGaugeGroup
import OAI.Yamabe.Gauge.MonopoleMap
import OAI.Yamabe.Monopole.FamilyDef
import OAI.Yamabe.Degree.GaugeDegree
import OAI.Yamabe.Fredholm.SobolevIsolation
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Gauge.Restriction
import OAI.Yamabe.Gauge.ConfigurationAction
import OAI.Yamabe.Gauge.EquationRestriction
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Degree.AffineInverse

/-!
Pullback along a diffeomorphism preserving the bundle data identifies the two Sobolev monopole
problems.
-/

namespace OAI

set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Fredholm.Monopoles
open Manifolds Sobolev Gauge Monopole
open scoped Yamabe.NormedInstances

venues X E
variable [DimensionLEFour E] [Boundaryless X] [CompactSpace X]
  {q : Equation X} {B B' : Bundle X SpinGaugeGroup}

section
venues Y F
variable [DimensionLEFour F] [Boundaryless Y] [CompactSpace Y]
  {q' : Equation Y} {C : Bundle Y SpinGaugeGroup}
  [Fact (B.Regular ⊤)] [Fact (C.Regular ⊤)]

/-- Invertible restriction gives an isomorphism. -/
private def restrictionIso (hq' : q'.RegularBackground C.rotationBundle)
    {f : Restriction B C} {r : Restriction C B}
    (hf : f.Regular) (hr : r.Regular) (hfits : f.Fits q q')
    (hl : f.comp r = Restriction.id C) (hr' : r.comp f = Restriction.id B) :
    Degree.EquationIso (configurationAction C (gaugeOrder+1)) (outputRepresentation C gaugeOrder) (monopoleMap C q' gaugeOrder)
      (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder) where
  groupHom := f.pullbackGauge _
  inverseHom := r.pullbackGauge _
  left_inv := fun _ => by
    rw [← SmoothGroupHom.comp_apply, ← hf.pullbackGauge_comp hr, hl, Restriction.pullbackGauge_id]
    rfl
  right_inv := fun _ => by
    rw [← SmoothGroupHom.comp_apply, ← hr.pullbackGauge_comp hf, hr', Restriction.pullbackGauge_id]
    rfl
  domainEquiv := Degree.ChangeOfVariables.affineOfInverse (f.pullbackConfig _) (r.pullbackConfig _)
    (fun _ => by
      rw [← ContinuousAffineMap.comp_apply, ← hf.pullbackConfig_comp hr, hl, Restriction.pullbackConfig_id]
      rfl)
    (fun _ => by
      rw [← ContinuousAffineMap.comp_apply, ← hr.pullbackConfig_comp hf, hr', Restriction.pullbackConfig_id]
      rfl)
  targetEquiv := ContinuousLinearEquiv.equivOfInverse (f.pullbackOutput _) (r.pullbackOutput _)
    (fun _ => by
      rw [← ContinuousLinearMap.comp_apply, ← hf.pullbackOutput_comp hr, hl, Restriction.pullbackOutput_id]
      rfl)
    (fun _ => by
      rw [← ContinuousLinearMap.comp_apply, ← hr.pullbackOutput_comp hf, hr', Restriction.pullbackOutput_id]
      rfl)
  map_action := hf.pullbackConfig_act _
  map_representation := hf.pullbackOutput_lin _
  map_f := fun x => (hf.Q_pullbackConfig hfits hq' _ x).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [DimensionLEFour E] [Boundaryless X] [CompactSpace X] [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [DimensionLEFour F] [Boundaryless Y] [CompactSpace Y] in
private theorem bijective_restriction {e : X ≃ₜ Y} (he : Smooth ⊤ e) (hi : Smooth ⊤ e.symm) (x) :
    Function.Bijective (diff e x) := by
  have h : LocalInverseAt ⊤ e e.symm x :=
    ⟨he _, hi _, .of_forall e.symm_apply_apply, .of_forall e.apply_symm_apply⟩
  exact (h.of_le le_top).diff_bijective

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] [MeasurableSpace Y] [BorelSpace Y] [Boundaryless Y] in
public theorem exists_transport_iso (hq' : q'.RegularBackground C.rotationBundle)
    {e : X ≃ₜ Y} (he : Smooth ⊤ e) (hi : Smooth ⊤ e.symm)
    {u : X → SpinGaugeGroup} (hu : (C.pull e).SmoothBundleMap B ⊤ u) :
    Nonempty (Degree.EquationIso (configurationAction C (gaugeOrder+1)) (outputRepresentation C gaugeOrder) (monopoleMap C q' gaugeOrder)
      (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder)
      (monopoleMap B ((q'.pull e).frame (C.rotationBundle.pull e) B.rotationBundle (SpinGaugeGroup.rot ∘ u)) gaugeOrder)) := by
  let f : Restriction B C := ⟨e, u⟩
  let r : Restriction C B := ⟨e.symm, u⁻¹ ∘ e.symm⟩
  have hf : f.Regular := ⟨he, bijective_restriction he hi, hu⟩
  have hr : r.Regular := by
    have h := hu.inv.pull hi
    rw [Bundle.pull_pull, Homeomorph.self_comp_symm, Bundle.pull_id] at h
    exact ⟨hi, bijective_restriction hi he, h⟩
  refine ⟨restrictionIso hq' hf hr rfl ?_ ?_⟩
  · ext <;> simp [f, r, Restriction.comp, Restriction.id, Restriction.vertical]
  · ext <;> simp [f, r, Restriction.comp, Restriction.id, Restriction.vertical]

end

public abbrev FullIso (q : Equation X)
    (B B' : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] [Fact (B'.Regular ⊤)] :=
  Degree.EquationIso (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder)
    (configurationAction B' (gaugeOrder+1)) (outputRepresentation B' gaugeOrder) (monopoleMap B' q gaugeOrder)

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem exists_iso [Fact (B.Regular ⊤)] [Fact (B'.Regular ⊤)]
    (hrot : B.rotationBundle = B'.rotationBundle) (hq : q.RegularBackground B.rotationBundle)
    (u : X → SpinGaugeGroup) (hu : B.Gauge B' ⊤ u) :
    ∃ e : FullIso q B B',
      (∀ g, (e.groupHom g).val = u * g.val * u⁻¹) ∧
      (∀ z, SolutionSet q B z → e.domainEquiv (toConfigurationSpace B (gaugeOrder+1) z) =
        toConfigurationSpace B' (gaugeOrder+1) (B.act B' u z)) := by
  let f := Restriction.vertical B' B u
  let r := Restriction.vertical B B' u⁻¹
  have hf : f.Regular := Restriction.ok_vertical hu.smoothBundleMap
  have hr : r.Regular := Restriction.ok_vertical hu.inv.smoothBundleMap
  have hfits : f.Fits q q := Restriction.fits_vertical hu hrot q
  have hl : f.comp r = Restriction.id B := by ext <;> simp [f, r, Restriction.vertical, Restriction.comp, Restriction.id]
  have hr' : r.comp f = Restriction.id B' := by ext <;> simp [f, r, Restriction.vertical, Restriction.comp, Restriction.id]
  let e : FullIso q B B' :=
    restrictionIso hq hf hr hfits hl hr'
  refine ⟨e, fun g => hf.pullbackGauge_val _ g, ?_⟩
  intro z hz
  change f.pullbackConfig (gaugeOrder+1) (toConfigurationSpace B (gaugeOrder+1) z) = _
  apply config_injective
  rw [Restriction.config_pullbackConfig_vertical hu.smoothBundleMap,
    config_toConfigurationSpace (sobolevConfig_of_xSm hz.1), config_toConfigurationSpace (sobolevConfig_of_xSm (hz.act hq hrot hu).1)]

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem _root_.OAI.Yamabe.Fredholm.monopoleMap_iso [Fact (B.Regular ⊤)] [Fact (B'.Regular ⊤)]
    (hrot : B.rotationBundle = B'.rotationBundle) (hq : q.RegularBackground B.rotationBundle)
    (u : X → SpinGaugeGroup) (hu : B.Gauge B' ⊤ u) :
    Nonempty (Degree.EquationIso (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder)
      (configurationAction B' (gaugeOrder+1)) (outputRepresentation B' gaugeOrder) (monopoleMap B' q gaugeOrder)) := by
  obtain ⟨e, _⟩ := exists_iso hrot hq u hu
  exact ⟨e⟩

end Yamabe.Fredholm.Monopoles

end

end OAI
