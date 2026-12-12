module

public import OAI.Yamabe.CountTransfer.Hypotheses
public import OAI.Yamabe.TorusCap.FillingDegree
public import OAI.Yamabe.RoundObstruction.CountedEndpoint
public import OAI.Yamabe.Monopole.SpinGauge

/-!
The calibration certificate identifies the split bundle up to gauge and records its absolute degree.
-/

@[expose] public section

noncomputable section

namespace OAI.Yamabe.CountTransfer

open Manifolds Monopole TorusCap RoundObstruction Clutching

/-- The split combined structure on a closed space of a stage. -/
abbrev canonical (s : CountTransfer) (p : FillingSide) : Bundle (s.filling p) SpinGaugeGroup :=
  (s.rotationBundle p).bundle.push SpinGaugeGroup.split

/-- Certificate of the full count on the new filling of a stage.
Use in the context of `Hypotheses`, which provides compactness and freeness at
target charge (the `EndpointConditions` property). -/
structure Certificate (s : CountTransfer) : Prop extends
    endpoint : CountedEndpoint (s.orientation .new) (s.rotationBundle .new).bundle
      (s.equation .new) (fillingDegreeFormula s.index) where
  canonical_regular : (s.canonical .new).Regular ⊤
  canonical_rotationBundle : (s.canonical .new).rotationBundle = (s.rotationBundle .new).bundle
  canonical_charge : charge (s.orientation .new) (s.canonical .new).adjointGaugeBundle = target
  degree (B : Bundle (s.filling .new) SpinGaugeGroup) : B.Regular ⊤ → B.rotationBundle = (s.rotationBundle .new).bundle →
    charge (s.orientation .new) B.adjointGaugeBundle = target →
    (∃ g, B.Gauge (s.canonical .new) ⊤ g) ∧
    Fredholm.count? (s.equation .new) B Set.univ (fun _ => True) = some (fillingDegreeFormula s.index)

/-- The manifold is a new filling of index `k` with a certified monopole count. -/
def Calibrated (k : ℕ) (X : MeasuredManifold.{0} E4) : Prop :=
  ∃ (s : CountTransfer) (ρ ε : ℝ), s.index = k ∧ s.Hypotheses ρ ε ∧ s.filling .new = X ∧ s.Certificate

/-- Extract an orientation and an equation with its count. -/
theorem Calibrated.exists_countedEndpoint {k : ℕ} {X : MeasuredManifold.{0} E4} [Boundaryless X]
    [CompactSpace X]
    [ConnectedSpace X] (h : Calibrated k X) :
    ∃ (o : Orientation X) (P : Bundle X SO4) (q : Equation X),
      o.Regular ∧ CountedEndpoint o P q (fillingDegreeFormula k) := by
  obtain ⟨s, _, _, rfl, h, rfl, hc⟩ := h
  exact ⟨s.orientation .new, (s.rotationBundle .new).bundle, s.equation .new, h.oriented _, hc.endpoint⟩

end OAI.Yamabe.CountTransfer

end

end
