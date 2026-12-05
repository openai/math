module

public import OAI.Yamabe.TorusCap.Boundary.CollarTraceDefinitions
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.TorusCap.Boundary.CollarCut
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Manifolds.Bundle.ConnectionExistence
import OAI.Yamabe.Manifolds.Tube.Basic
import OAI.Yamabe.Manifolds.Bundle.VectorSections
public import OAI.Yamabe.TorusCap.Boundary.CollarJetCalculus
public import OAI.Yamabe.TorusCap.Bochner.PackedTraces
public import OAI.Yamabe.Gauge.SobolevAugmentation
public import OAI.Yamabe.Manifolds.FramedBundle.Basic

namespace OAI

/-!
# Choosing an affine origin

An absolute configuration whose restriction is zero on a seam
neighborhood exists: extend the zero local configuration by a cutoff
(that is, patch connections). This eliminates a shift term from the jets.
-/

set_option autoImplicit false

public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Collar.RestrictionCalculus
open Manifolds Sobolev OAI.Yamabe.Boundary Monopole Gauge

open Set Filter Topology

venues X EX
include EX
variable [CompactSpace X] [DimensionLEFour EX]
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup}

omit [MeasurableSpace X] [BorelSpace X] in
theorem exists_basepoint (ht : t.Regular) (hB : B.Compatible t) (m : ℕ) [HighOrder m] :
    ∃ x : ConfigurationSpace B.bundle m, configurationLocal t B (configuration x) =ᶠ[Jet.nb t.side] 0 := by
  let z := uncutConfig t B 0
  have hc : EqOn (configurationLocal t B z) (fun _ => 0) t.domain := by
    intro p hp
    have h : cutConfig t B z p = 0 := cutConfig_uncutConfig ht hB 0 hp
    exact (congrArg pack h).trans (map_zero _)
  have hv (p : X) : (z p).2 = 0 := map_zero (SpinGaugeGroup.pos (B.frame (t.inv p)))
  obtain ⟨r, hr, hr'⟩ := exists_between t.width_pos
  let K := t.embedding '' {p ∈ t.domain | |p.1| ≤ r}
  have hK : IsClosed K := (ht.compact_strip hr').isClosed
  have hz : ∀ p ∈ K, B.bundle.adjointGaugeBundle.SmoothConnectionAt ⊤ z.A p := by
    rintro _ ⟨p, ⟨hp, _⟩, rfl⟩
    have ha : B.bundle.SmoothConfigAt ⊤ z (t p) :=
      (smoothWithinAt_configurationLocal_iff ht hB hp).mp
        (smoothWithin_const.congr_of_eventuallyEq_of_mem hc.eventuallyEq_nhdsWithin hp)
    exact ha.A
  have hb : B.bundle.adjointGaugeBundle.Regular ⊤ := hB.regular_bundle.push SpinGaugeGroup.adj
  obtain ⟨A, hA, hAz⟩ := hb.exists_conn_extend hK hz
  let z' : Configuration X := fun p => (A p, 0)
  have : Fact (B.bundle.Regular ⊤) := ⟨hB.regular_bundle⟩
  have hz' : SobolevConfig B.bundle m z' := sobolevConfig_of_xSm (.mk hA Bundle.smoothSection_zero)
  use toConfigurationSpace B.bundle m z'
  rw [config_toConfigurationSpace hz']
  have hd : (t.shrink hr hr'.le).domain ∈ Jet.nb t.side :=
    Jet.dom_mem_nb (t.shrink hr hr'.le)
  filter_upwards [hd] with p hp
  obtain ⟨hp, hp'⟩ := (t.shrink_domain hr hr'.le).mp hp
  have hk : t p ∈ K := ⟨p, ⟨hp, hp'.le⟩, rfl⟩
  have he : z' (t p) = z (t p) := Prod.ext (hAz _ hk).self_of_nhds (hv _).symm
  exact (congrArg pack (cutConfig_congr t B he)).trans (hc hp)

variable {m : ℕ} [HighOrder m] {i : ℕ}

omit [CompactSpace X] [DimensionLEFour EX] [HighOrder m] [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space
    X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem configurationLocal_base {a : ConfigurationSpace B.bundle m}
    (h : configurationLocal t B (configuration a) =ᶠ[Jet.nb t.side] 0)
    (x : ConfigurationSpace B.bundle m) :
    configurationLocal t B (configuration x) =ᶠ[Jet.nb t.side] variationLocal t B (x - a).val := by
  have he : configuration x = configuration a + (x-a).val := by rw [← config_sub_config, add_sub_cancel]
  rw [he, configurationLocal_add]
  exact (h.add (EventuallyEq.refl _ _)).trans (EventuallyEq.of_eq (zero_add _))

omit [MeasurableSpace X] [BorelSpace X] in
/-- A linear formula for variation jets also determines absolute jets. -/
theorem jets_of_linear (ht : t.Regular) (hB : B.Compatible t)
    (J : ConfigurationSpace B.bundle m →L[ℝ] Trace (m-i) BoundaryFiber)
    (hJ : ∀ x : ConfigurationSpace B.bundle m, (J x).coef = Jet.coeff t.side (variationLocal t B x) i) :
    (∀ x, (configurationJets t B m i x).coef = Jet.coeff t.side (configurationLocal t B (configuration x)) i) ∧
    variationJets t B m i = J := by
  obtain ⟨a, ha⟩ := exists_basepoint ht hB m
  let A := J.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (J a)
  let P (A : ConfigurationSpace B.bundle m →ᴬ[ℝ] Trace (m-i) BoundaryFiber) :=
    ∀ x, (A x).coef = Jet.coeff t.side (configurationLocal t B (configuration x)) i
  have hA : P A := by
    intro x
    change (J x - J a).coef = _
    rw [← map_sub, hJ, Jet.coeff_congr (configurationLocal_base ha x)]
  have hs : P (configurationJets t B m i) := Classical.epsilon_spec ⟨A,hA⟩
  have he : configurationJets t B m i = A := ContinuousAffineMap.ext fun x =>
    Modes.coef_injective ((hs x).trans (hA x).symm)
  refine ⟨hs, ?_⟩
  rw [variationJets, he]
  simp [A]

end Yamabe.TorusCap.Boundary.Collar.RestrictionCalculus

end
end
end OAI

namespace OAI

/-!
# Physical and packed configuration jets

By packaging variations (using the solder), we're really just looking
at jets of sections of a bundle associated to the structure group.
This produces an explicit model for the jets. Surjectivity will follow
jointly for all jets, and restriction to pieces can also be analyzed in
this picture.
-/

set_option autoImplicit false

public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Collar.RestrictionCalculus
open Manifolds Sobolev OAI.Yamabe.Boundary Monopole Gauge

open Filter

venues X EX
include EX
variable [CompactSpace X] [DimensionLEFour EX]
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}
variable {m : ℕ} [HighOrder m] {i : ℕ}

variable (h : CollarCompatible t B q)
include h

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [DimensionLEFour EX] in
theorem solder_ready : B.bundle.rotationBundle.SmoothSolder ⊤ q.solderForm := fun x => h.validEquation.solder x trivial

omit [MeasurableSpace X] [BorelSpace X] in
theorem variationLocal_rep (x : ConfigurationSpace B.bundle m) :
    variationLocal t B x =ᶠ[Jet.nb t.side]
      Bochner.packConfiguration ∘ (B.push fullSymbol.ρ).inTubeFrame t (sobolevDomainIdentification B.bundle q.solderForm m x) := by
  rw [show (sobolevDomainIdentification B.bundle q.solderForm m x).val = _ from funext (sobolevDomainIdentification_apply h.bundle.regular_bundle (solder_ready h) x)]
  filter_upwards [Jet.dom_mem_nb t] with p hp
  exact Bochner.cutV_pack h x p hp

omit [MeasurableSpace X] [BorelSpace X] in
theorem coefV (hi : i < m) (x : ConfigurationSpace B.bundle m) :
    (Bochner.configurationTrace (m-i)
      ((B.push fullSymbol.ρ).normalJet t m i (sobolevDomainIdentification B.bundle q.solderForm m x))).coef =
      Jet.coeff t.side (variationLocal t B x) i :=
  coef_of_rep h.tube (h.bundle.push fullSymbol.ρ) _ Bochner.packConfiguration (variationLocal_rep h x) hi

omit [MeasurableSpace X] [BorelSpace X] in
theorem jets_packed (hi : i < m) :
    (∀ x, (configurationJets t B m i x).coef = Jet.coeff t.side (configurationLocal t B (configuration x)) i) ∧
      variationJets t B m i =
        (Bochner.configurationTrace (m-i)).toContinuousLinearMap ∘L
          (B.push fullSymbol.ρ).normalJet t m i ∘L sobolevDomainIdentification B.bundle q.solderForm m :=
  jets_of_linear h.tube h.bundle _ (coefV h hi)

omit [MeasurableSpace X] [BorelSpace X] in
theorem variationJets_eq (hi : i < m) (x : ConfigurationSpace B.bundle m) :
    variationJets t B m i x =
      Bochner.configurationTrace (m-i) ((B.push fullSymbol.ρ).normalJet t m i (sobolevDomainIdentification B.bundle q.solderForm m x)) := by
  rw [(jets_packed h hi).2]; rfl

end Yamabe.TorusCap.Boundary.Collar.RestrictionCalculus

end

end

end OAI
