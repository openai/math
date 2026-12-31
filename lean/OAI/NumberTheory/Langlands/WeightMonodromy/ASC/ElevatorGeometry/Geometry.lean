module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Seam
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Sky.BasicEnergy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Extra geometry for pressure response

Auxiliary hypothesis used to construct an ASC Elevator by assembling
an engine on slot screens.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open ArithmeticIntersections GaloisReciprocity

/-- Needed in addition to Ambient. -/
structure ElevatorGeometry {R : Arith} {K : Sky} (k : Seat R K) : Prop where
  full : Arith.Full R
  trimmed : Arith.Trimmed R
  energy : K.BasicEnergy
  seat : k.Valid
  peel : ∃ P : k.Peeler, P.Valid

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
