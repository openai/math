module

public import OAI.Yamabe.CountTransfer.Matching
public import OAI.Yamabe.TorusCap.Marking.Marker
public import OAI.Yamabe.Localization.SeamBounds
public import OAI.Yamabe.Gauge.ConfigurationAction
public import OAI.Yamabe.TorusCap.Boundary.CollarTraceDefinitions
public import OAI.Yamabe.TorusCap.Boundary.CollarRestrictionDefinitions
public import OAI.Yamabe.TorusCap.TraceDecomposition

namespace OAI

/-!
# Capturing closed solutions at the seam

This is the closed → transmission guard direction. It lets us
cut a closed solution in the lifted holonomy sector, after one gauge.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Yamabe.Localization.Seam

open Manifolds Monopole Gauge TorusCap TorusCap.Marking TorusCap.Boundary.Collar

/-- Smooth marked solutions can be gauged into the guard with trace
on the Coulomb slice. Moreover the gauge lies in the identity component. -/
def RestrictionEstimates (s : CountTransfer) (ρ : ℝ) : Prop :=
  ∀ {p : Slope} {t : TorusAngles} {e : FramedBundle s.exterior Tor3 SpinGaugeGroup} {B : Bundle (s.filling p) SpinGaugeGroup}
    {v : DiskBundle → SpinGaugeGroup} {u : s.exterior → SpinGaugeGroup} {fr : ℝ × Tor3 → SpinGaugeGroup}
    [Fact (B.Regular ⊤)] [Fact (e.bundle.Regular ⊤)],
  t ∈ p.labels → s.Sector e → s.Mark p B v → s.Matching p t e B v u fr →
  ∀ x : ConfigurationSpace B (gaugeOrder + 1), B.SmoothConfig ⊤ (configuration x) → (s.equation p).operator B (configuration x) = 0 →
  Label.MarkedConfiguration p t (restriction (s.glue p).right B v (configuration x)) →
  ∃ g : SobolevGaugeGroup B (gaugeOrder + 2), g ∈ connectedComponent 1 ∧
    let x' := (configurationAction B (gaugeOrder + 1)).act g x
    let xf := configurationSplitting (s.glue p) (s.bundleGluing p t e B v u fr) (gaugeOrder + 1) x'
    TangentialTrace.longitudinalProjection t (TangentialTrace.coeTrace.symm (configurationTrace (s.glue p).tube ⟨B,fr⟩ (gaugeOrder + 1) x') - referenceTrace t) = 0 ∧
    TransmissionBounds s e ρ p t (configuration xf.1) (configuration xf.2)

end Yamabe.Localization.Seam

end

end

end OAI
