module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Excess
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rack.PolarBase

/-!
# Bare cuts on a surface

Three extra laws for excess estimates. In fabrication, `plate` comes
from decreasing densities on the depth coordinate.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface

variable {K : Sky} {S : Static} (F : Surface K S)

/-- Polarization input at a regular shape. -/
structure Plate (X : Shape K) : Prop where
  /-- Lower semicontinuity at bare points even under passive extensions. -/
  anchored : (F.slot X).toRack.Anchored (fun _ w => (F.fee X).bill w)
  scalar {Z : Shape K} (m : Z.Starts X) (s : Z.side = X.side) :
    X.scalarBill Z ≤ (F.fee X).bill (F.into m (A := finiteKit.unit) ⊤)
  plate {A} (w : (F.slot X).Cut A) :
    ∃ (Z : Shape K) (m : Z.Starts X), Z.side = X.side ∧
      rdist w (F.into m ⊤) ≤ (F.slot X).toRack.apartDist w w

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface
