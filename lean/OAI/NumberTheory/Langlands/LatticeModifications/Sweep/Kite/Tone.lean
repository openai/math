module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kite
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Loft

/-!
# The tone in the interior of both axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

namespace Kite
open Probe Cache
variable {M : Type} {X Y : Dial} {d : ℕ}
open Lab
variable [PricingAPI] [RoofLaw] {k : Kite M X Y}

variable (k) in
def tone (p : k.x.Rod d) (v : X.C.Obj) (z w : ℍ) : Fare :=
  loft (Y.price w) d z ((k.line p).tgt.h.obj v)

end Kite
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
