module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GoodWire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Good wires on a spindle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Mixed

class SpindleWireAPI : Prop where
  spindleWire {B : Base} [B.Regular] [B.R.Full] {s : Spindle B.R}
    (hs : s.Valid B.pal Set.univ 1) {w : ℝ} (hw : 0 < w) (K : GField) :
    GoodWire B K ⟨s.X w,s.slot w K⟩ w

export SpindleWireAPI (spindleWire)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
