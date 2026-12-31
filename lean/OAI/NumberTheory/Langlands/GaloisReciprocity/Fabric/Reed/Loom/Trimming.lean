module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Depth
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Plate
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Mantle
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Exhibit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.BasicEnergy

/-!
# Completing the Loom
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

theorem trim [Bend] (d : Surface.DepthAPI) : L.Trim where
  half := L.half_canvas
  excess := L.excess
  pad l h := d _ c.basicEnergy h (L.depthAdd l)
  mantle l _ := L.mantle l

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
