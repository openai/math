module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GoodWire
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.MotionArtin

/-!
# Atlas wires for the emitter

The Artin projection of an Atlas label provides epoch wires with good
motion.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections FundamentalCurve

class WarmAPI : Prop where
  warm {B E : Base} [B.Valid] [E.Valid] {T : Tower B} [T.Valid]
    (A : T.Atlas) [A.Valid] {r : Arith.Reversal B.R E.R} (hr : B.Dual E r)
    (F : GField) {w : ℝ} (hw : 0 < w) :
    GoodWire E F ⟨r.bundle (A.tape.T w),
      fun f => r.cut ((A.label.post (GalCompact.artin T.K F)).kernel w f)⟩ w

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
