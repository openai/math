module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.LensRead
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Front deficit

Pure response construction (P7, used also as a tool in P8).
The most basic consequence of
the asymptotic capacity calculation is a lower bound on read cost,
that doesn't require peeling or any of the more advanced tools here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}


/-- Front deficit. The intercept plus the slot moment times the read mass. -/
def deficit (S : Seat R K) (C : R.Bundle) (A : Profile K.G)
    (B : S.Ink C) : EReal :=
  S.xi C A B + ↑(A.moment * (S.occ C A B).mass)

/-- Global theorem interface: any raw read on a regular slot,
with neutral coefficient, has nonnegative front deficit. -/
class DeficitAPI : Prop where
  nonneg {R : Arith} {K : Sky} [Arith.Ambient R] [Arith.Full R] [Arith.Trimmed R]
    {S : Seat R K} {C : R.Bundle} {A : Profile K.G} {B : S.Ink C} :
    S.Valid → C.Neutral → K.Regular A → S.Read C A B →
      0 ≤ S.deficit C A B

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
