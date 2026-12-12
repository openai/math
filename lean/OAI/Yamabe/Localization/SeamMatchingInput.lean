module

public import OAI.Yamabe.CountTransfer.Matching
public import OAI.Yamabe.TorusCap.Marking.Marker
public import OAI.Yamabe.Localization.SmallEnergyBounds

/-!
Energy and holonomy hypotheses for restricting a closed solution to the collar and cap.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Localization.Seam

open Manifolds Monopole TorusCap TorusCap.Marking

/-- Energy and core estimates needed on closed solutions to capture
them in the surgery guard. -/
def RestrictionData (s : CountTransfer) (L δ : ℝ) : Prop :=
  ∀ {p : FillingSide} {t : TorusAngles} {e : FramedBundle s.exterior Tor3 SpinGaugeGroup} {B : Bundle (s.filling p) SpinGaugeGroup}
    {v : DiskBundle → SpinGaugeGroup} {u : s.exterior → SpinGaugeGroup} {fr : ℝ × Tor3 → SpinGaugeGroup},
  t ∈ (s.slope p).labels → s.Sector e → s.Mark p B v → s.Matching p t e B v u fr →
  ∀ z, B.SmoothConfig ⊤ z → (s.equation p).operator B z = 0 →
    SmallEnergyOn (s.equation p) B z L δ ((s.glue p).tube.range ∪ Set.range (s.glue p).right) ∧
    s.clamp e.bundle
      ((B.pull (s.glue p).left).act e.bundle u (Configuration.pull (s.glue p).left z)) < 0 ∧
    let pair := Label.holonomyPair (restriction (s.glue p).right B v z)
    dist (pair.1 ^ (s.slope p).multiplicity) GaugeGroup.z ≤ δ ∧ dist pair.2 1 ≤ δ

end Yamabe.Localization.Seam

end

end

end OAI
