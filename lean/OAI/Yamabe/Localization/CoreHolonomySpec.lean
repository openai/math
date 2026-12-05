module

public import OAI.Yamabe.CountTransfer.Compatibility
public import OAI.Yamabe.CountTransfer.Sectors
public import OAI.Yamabe.TorusCap.Marking.Marker
public import OAI.Yamabe.Localization.SmallEnergyBounds
public import OAI.Yamabe.Localization.EnergyHypotheses
public import OAI.Yamabe.Localization.CoreGeometry

/-! The energy bounds constrain powers of the core holonomies at the endpoints and along the original closed path. -/

namespace OAI

/-! Core holonomy statements. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances
open Monopole TorusCap.Marking

/-- At the endpoints, small-energy conditions including surgery-region
control imply core power estimates and membership in the label window. -/
def EndpointHolonomyBounds (L η δ R : ℝ) : Prop :=
  ∀ {s : CountTransfer} {p : Slope} {b : HybridGeometry (s.filling p)} {B : Bundle (s.filling p) SpinGaugeGroup} {v : DiskBundle → SpinGaugeGroup}
    {z : Configuration (s.filling p)} {A C t ε : ℝ},
    s.Compatible → s.Mark p B v →
    Energy.EstimateHypotheses b (s.orientation p) (s.equation p) B z A C t →
    Energy.EnergyBounds b (s.equation p) B z L ε → ε ≤ Real.exp (-R) →
    ExteriorHolonomy (s.orientation p) b R (s.glue p).tube →
    Seam.SmallEnergyOn (s.equation p) B z L δ ((s.glue p).tube.range ∪ Set.range (s.glue p).right) →
    let pair := Label.holonomyPair (restriction (s.glue p).right B v z)
    dist (pair.1 ^ p.nat) GaugeGroup.z ≤ η ∧ dist pair.2 1 ≤ η ∧ pair ∈ Label.window p

/-- Along the old-cap path, the physical pocket replaces the fixed surgery
region. Small energy still implies window membership. -/
def CoreHolonomyBounds (coreModel : CoreModel) (A T L R : ℝ) : Prop :=
  ∀ {X : MeasuredManifold.{0} E4} [CompactSpace X] [ConnectedSpace X] [Boundaryless X]
    {o : Orientation X} {b : HybridGeometry X} {j : DiskBundle → X} {r : DiskBundle → SO4}
    {q : Equation X} {B : Bundle X SpinGaugeGroup} {v : DiskBundle → SpinGaugeGroup} {z : Configuration X}
    {C t ε : ℝ} {hot : Prop},
    Smooth ⊤ j → Function.Injective j → Clutching.MarkedFillings.IsMark j r B v →
    Energy.EstimateHypotheses b o q B z A C t →
    Energy.EnergyBounds b q B z L ε → ε ≤ Real.exp (-R) → (hot → t = T) →
    CoreHolonomy coreModel R hot o b j (Solder.rotate r (Solder.pull j q.solderForm)) →
    Label.holonomyPair (restriction j B v z) ∈ Label.window .old

end Yamabe.Localization.Holonomy

end

end OAI
