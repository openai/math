module

public import OAI.Yamabe.TorusCap.Slope.SlopeFacts
public import OAI.Yamabe.TorusCap.Chambers.LabelRoots

/-! # Power constraint on labels, both slopes -/

namespace OAI

namespace Yamabe.TorusCap.Slope
open Yamabe.Monopole Yamabe.TorusCap.Chambers

public theorem root_labels {p : Slope} {t : TorusAngles} (ht : t ∈ p.labels) :
    DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z := by
  cases p with
  | old => exact root_labels₂ ht
  | new => exact root_labelsNew ht

end Yamabe.TorusCap.Slope

end OAI
