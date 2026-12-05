module

public import OAI.Yamabe.Localization.TorusAnnulus
public import OAI.Yamabe.Localization.EnergyHypotheses
public import OAI.Yamabe.TorusCap.Boundary.CollarCutDefinitions
public import OAI.Yamabe.TorusCap.BoundaryHolonomyData

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy
open Manifolds Monopole TorusCap Boundary.Collar
open TopologicalSpace
open scoped Yamabe.NormedInstances

/-- The sampled-short-holonomy property for pipe cuts, for given sup bound,
tolerance and scale, quantified over spaces and geometries. -/
def ExteriorSampled (L η R : ℝ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [Space X] [Model X E4]
    [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X]
    {o : Orientation X} {b : HybridGeometry X} {q : Equation X} {B : FramedBundle X Tor3 SpinGaugeGroup} {z : Configuration X}
    {A C t ε : ℝ} {w : Tube X Tor3},
    Energy.EstimateHypotheses b o q B.bundle z A C t →
    Energy.EnergyBounds b q B.bundle z L ε → ε ≤ Real.exp (-R) →
    ExteriorHolonomy o b R w →
    CollarCompatible w B q →
    Sampled η (configurationPointwiseTrace w B z)

end Yamabe.Localization.Holonomy

end

end OAI
