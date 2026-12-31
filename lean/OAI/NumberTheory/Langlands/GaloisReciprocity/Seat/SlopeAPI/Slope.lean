module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Slot slope bound

At every width and above every Jordan slot, height of a cut is
at least the moment of that slot times the rank of the quotient.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections

class SlopeAPI : Prop where
  bound {R : Arith} [Arith.Ambient R] {K : Sky} {S : Seat R K} (s : S.Valid)
    {C : R.Bundle} (hc : C.Neutral) {w : ℝ} (hw : 0 ≤ w)
    {F : Profile K.G} (hf : F.Jordan) {X : S.Ecut C w} (hx : S.slot C w F ≤ X) :
    ↑(F.moment * (w * C.rank - rk X) : ℝ) ≤ S.ht C w X

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
