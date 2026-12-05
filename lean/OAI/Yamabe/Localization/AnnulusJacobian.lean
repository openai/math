module

public import OAI.Yamabe.Localization.TorusAnnulus
public import OAI.Yamabe.Localization.EnergyHypotheses
public import OAI.Yamabe.Localization.HolonomyFrameDef
public import OAI.Yamabe.TorusCap.BoundaryHolonomyLoop

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy
open Manifolds Monopole TorusCap
open TopologicalSpace
open scoped Yamabe.NormedInstances

/-- The sampled-short-holonomy property at corridor endpoints, for given sup bound,
tolerance and scale, quantified over spaces and geometries. -/
def SmallOnAnnulus (L η R : ℝ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [Space X] [Model X E4]
    [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X]
    {o : Orientation X} {b : HybridGeometry X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
    {A C t ε : ℝ} {c : TorusAnnulus X} {T : FrameTest X Tor3},
    Energy.EstimateHypotheses b o q B z A C t →
    Energy.EnergyBounds b q B z L ε → ε ≤ Real.exp (-R) →
    c.Valid o b R →
    T.Regular B → T.dom = Set.univ →
    (∀ y, T.f y = c.parametrization (c.innerRadius,y)) →
    (∀ y v, T.θ q.solderForm y v = c.coframe (c.innerRadius,y) (0,v)) →
    ∃ y : Tor3, ∀ i : Fin 3, i ≠ 0 →
      dist (T.holonomy B z (yLoop (Pi.single i 1) y)) 1 ≤ η

end Yamabe.Localization.Holonomy

end

end OAI
