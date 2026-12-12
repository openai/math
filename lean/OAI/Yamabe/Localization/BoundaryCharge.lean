module

public import OAI.Yamabe.TorusCap.Chambers.Basic
public import OAI.Yamabe.TorusCap.SlopeLabels
public import OAI.Yamabe.TorusCap.Flux.BoundaryIntegrals
public import OAI.Yamabe.Localization.CylinderEdges
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeIdentities
import OAI.Yamabe.TorusCap.Slope.SlopeFacts
import OAI.Yamabe.TorusCap.Flux.Estimate
import OAI.Yamabe.TorusCap.Flux.Reference
import OAI.Yamabe.TorusCap.Chambers.Chamber
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity

/-!
Boundary flux estimates for the collar and seam tests. Uniformity on the transmission side
uses finiteness of the chosen set of slopes and their labels.
-/

namespace OAI

set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Seam.ChernWeil.ChargeEstimates

open scoped Yamabe.NormedInstances
open Manifolds TorusCap

open Monopole TorusCap.Boundary.Collar TorusCap.Boundary.TemporalGauge
open Set Filter Topology

-- Small temporal size implies pointwise closeness on the seam.
venues X E
omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
public theorem trace_close {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup}
    (ht : t.Regular) (hw : 1 / 8 < t.width) (hB : B.Compatible t)
    {z : Configuration X} (hz : B.bundle.SmoothConfig ⊤ z) {u : TangentialTrace} (he : ⇑u = configurationPointwiseTrace t B z)
    {θ : TorusAngles} {ρ : ℝ} (hs : tubeSize t B θ z ≤ ρ) (y : Tor3) :
    ‖u y - flatReference θ‖ ≤ ρ := by
  rw [he]
  exact (trace_le ht hw hB (fun x _ => (hz x).of_le le_top) θ y).trans hs

public theorem eventually_good {S : Set Slope} (hS : S.Finite) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ p ∈ S, ∀ φ ∈ p.labels, ∀ θ ∈ Chambers.alcove,
        ∀ {tx h u v}, TraceTest tx φ θ h u v → h ∈ Icc 0 1 →
          (∀ y, ‖u y - flatReference θ‖ ≤ ρ) →
          (∀ y, ‖v y - flatReference φ‖ ≤ ρ) →
          Flux.EnergyBoundsAt η u v := by
  obtain ⟨δ, hδ, hs⟩ := Flux.good_supported hη Chambers.isCompact_alcove
  refine hS.eventually_all.mpr fun p _ => p.finite_labels.eventually_all.mpr fun φ hφ => ?_
  obtain ⟨ε, hε, ht⟩ := Flux.good_transmission hη (Slope.res_labels hφ)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hε)]
    with ρ hρ hρ' θ hθ tx h u v test hh hu hv
  cases tx with
  | false =>
    have hp : Supported θ u ∧ v = referenceTrace φ := by simpa [TraceTest] using test
    rw [hp.2]
    exact (hs _ hθ _ hp.1 (fun y => (hu y).trans hρ)).of_referenceTrace φ
  | true =>
    have hp : θ = φ ∧ Transmission φ h u v := by simpa [TraceTest] using test
    rw [hp.1] at hu
    exact ht _ hh _ _ hp.2 (fun y => (hu y).trans hρ') (fun y => (hv y).trans hρ')

end Yamabe.Localization.Seam.ChernWeil.ChargeEstimates

end OAI
