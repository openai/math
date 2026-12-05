module

public import OAI.Yamabe.TorusCap.Marking.LabelCoreData
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Monopole.SpinGauge
public import OAI.Yamabe.Monopole.ConfigurationFiber
public import OAI.Yamabe.Localization.HolonomyDef
public import OAI.Yamabe.Localization.LiftedHolonomyDef

namespace OAI

/-!
The marking cut on disk bundle configurations.
Always use **global frame** (not boundary periodic frame).
-/

@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.Marking.Label

open Yamabe.Monopole Yamabe.Localization.Holonomy

/-- Effective-gauge pair (not lifted). -/
def holonomyPair (c : Configuration DiskBundle) : GaugeGroup × GaugeGroup :=
  (holonomy c.A (DiskBundle.core ∘ CoreTorus.loopA), holonomy c.A (DiskBundle.core ∘ CoreTorus.loopB))

/-- Lifted pair, from the connection in global frame. -/
def liftedHolonomy (c : Configuration DiskBundle) : LiftedPair :=
  (Yamabe.Localization.Holonomy.liftedHolonomy c.A (DiskBundle.core ∘ CoreTorus.loopA), Yamabe.Localization.Holonomy.liftedHolonomy c.A (DiskBundle.core ∘ CoreTorus.loopB))

/-- Marked cut near a lifted conjugacy class. -/
def MarkedConfiguration (p : Slope) (t : TorusAngles) (c : Configuration DiskBundle) : Prop :=
  Match p t (liftedHolonomy c)

/-- Winding along core longitudes, for gauges. -/
def windingPair (g : DiskBundle → SpinGaugeGroup) : LiftedPair :=
  (UniversalGaugeCover.wind (fun s => SpinGaugeGroup.vert (g (DiskBundle.core (CoreTorus.loopA s)))),
   UniversalGaugeCover.wind (fun s => SpinGaugeGroup.vert (g (DiskBundle.core (CoreTorus.loopB s)))))

end Yamabe.TorusCap.Marking.Label

end

end

end OAI
