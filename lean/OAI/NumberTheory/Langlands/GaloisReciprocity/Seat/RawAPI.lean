module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Generic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.HeightLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.ApertureLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Lens API: before peeling

Theorems of generic reads, change of width, aperture geometry.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections

variable {R : Arith} {K : Sky}

structure Laws (S : Seat R K) : Prop extends S.Valid, S.ReadLaw, S.HeightLaw, S.ApertureLaw

class RawAPI : Prop where
  laws {R : Arith} {K : Sky} [Arith.Ambient R] [Arith.Full R] [Arith.Trimmed R]
      {S : Seat R K} (h : S.Valid) : S.Laws

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
