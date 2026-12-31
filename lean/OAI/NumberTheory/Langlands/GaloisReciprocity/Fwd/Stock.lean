module

public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI

/-!
# Standing ambient inputs for slots over a Base
-/

@[expose] public section

noncomputable section

open Set

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections

class Stock : Prop where
  places (B : Base) [B.Valid] (U : Set Nat.Primes) : B.P.ValidOn U
  excess (B : Base) [B.Valid] : Arith.Excess B.R

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
