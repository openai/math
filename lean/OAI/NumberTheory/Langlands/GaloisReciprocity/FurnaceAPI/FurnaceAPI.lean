module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.CameraAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Envelope

/-!
# Furnace API (P8 §72)

From ignition and both envelopes to response and pressure.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections

class FurnaceAPI : Prop where
  pressure {R : Arith} [R.Ambient] [R.Full] [R.Trimmed]
      {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
      {F : Surface K S} {D : Deck k b F}
      (hk : k.Valid) (hu : k.t.uses = Set.univ) (hb : b.Valid)
      (hs : F.SlotLaw) (hl : F.LensLaw) (hi : F.IgniteLaw)
      (hd : D.Good) (hg : ∀ s, (D s).Gathers) (he : D.Envelopes) :
    F.ResponseLaw ∧ F.PressureLaw

end OAI.NumberTheory.Langlands.GaloisReciprocity
