module

public import OAI.Yamabe.TorusCap.TraceInterface

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Localization.Seam

open Monopole TorusCap

/-- Seam condition for localization estimates. Arguments:
* `tx = true`: transmission; `tx = false`: solo (dummy cap).
* `φ` cap reference, `θ` exterior reference.
* `h` transmission parameter (ignored when solo).
* `u` exterior, `v` cap trace (absolute, not centered). -/
def TraceTest (tx : Bool) (φ θ : TorusAngles) (h : ℝ) (u v : TangentialTrace) : Prop :=
  if tx then θ = φ ∧ Transmission φ h u v else Supported θ u ∧ v = referenceTrace φ

end Yamabe.Localization.Seam

end

end

end OAI
