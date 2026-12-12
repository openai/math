module

public import OAI.Yamabe.CountTransfer.Compatibility
public import OAI.Yamabe.CountTransfer.Sectors
public import OAI.Yamabe.TorusCap.Marking.Marker
public import OAI.Yamabe.Localization.SmallEnergyBounds
public import OAI.Yamabe.Localization.EnergyHypotheses
public import OAI.Yamabe.Localization.CoreGeometry

/-!
Core holonomy estimates at the two ends of a surgery and along the deformation of the
original filling.
-/

namespace OAI

set_option maxSynthPendingDepth 8
@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances
open Monopole TorusCap.Marking

/-- At the endpoints, small-energy conditions including surgery-region
control imply core power estimates and membership in the label window. -/
def EndpointHolonomyBounds (j : ℕ) (L η δ R : ℝ) : Prop :=
  ∀ {s : CountTransfer} {p : FillingSide} {b : HybridGeometry (s.filling p)} {B : Bundle (s.filling p) SpinGaugeGroup} {v : DiskBundle → SpinGaugeGroup}
    {z : Configuration (s.filling p)} {A C t ε : ℝ},
    s.index = j → s.Compatible → s.Mark p B v →
    Energy.EstimateHypotheses b (s.orientation p) (s.equation p) B z A C t →
    Energy.EnergyBounds b (s.equation p) B z L ε → ε ≤ Real.exp (-R) →
    ExteriorHolonomy (s.orientation p) b R (s.glue p).tube →
    Seam.SmallEnergyOn (s.equation p) B z L δ ((s.glue p).tube.range ∪ Set.range (s.glue p).right) →
    let pair := Label.holonomyPair (restriction (s.glue p).right B v z)
    dist (pair.1 ^ (s.slope p).multiplicity) GaugeGroup.z ≤ η ∧ dist pair.2 1 ≤ η ∧
      pair ∈ Label.window (s.slope p)

/-- Small energy along the original filling gives the required core holonomy bounds. -/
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
