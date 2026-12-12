module

public import OAI.Yamabe.CountTransfer.Sectors
public import OAI.Yamabe.Fredholm.ClosedEquations

/-!
Integrality and gauge null-homotopy conditions for marked bundles, and the existence of a
bundle attaining the specified absolute degree.
-/

namespace OAI

public section

namespace Yamabe.CountTransfer

open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching

/-- For every marked target bundle on the new filling, we have integrality
and any gauge restricts to the cap in the trivial homotopy class. -/
structure SectorConditions (s : CountTransfer) : Prop where
  integral : ∀ B v, s.Mark .new B v → ∀ S, Fredholm.HasIntegralCount (s.equation .new) B S
  null : ∀ B v, s.Mark .new B v → ∀ h, B.Gauge B 0 h →
    HomotopicToOne (MarkedFillings.capGauge (s.glue .new).right v v h)

/-- There is a target bundle on the new filling with the stated total
absolute count. -/
@[expose] def HasPredictedDegree (s : CountTransfer) : Prop :=
  ∃ B : Bundle (s.filling .new) SpinGaugeGroup,
    B.Regular ⊤ ∧ B.rotationBundle = (s.rotationBundle .new).bundle ∧ charge (s.orientation .new) B.adjointGaugeBundle = target ∧
    Fredholm.count? (s.equation .new) B Set.univ (fun _ => True) = some (fillingDegreeFormula s.index)

end Yamabe.CountTransfer

end

end OAI
