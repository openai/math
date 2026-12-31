module

public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw

/-!
# Horizontal fare at bare years

The raw price to be compared via a tiny lift.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open Supply Lab DG

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {T : Theme I}

def chime (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) (H : F → ℚ)
    (z : ℂ) (X : (cpx (x.raw U F m)).Obj) : Fare :=
  ((x.venue U .direct F m).P.price (fun i => z * (H i : ℂ))).fare
    ((x.matrix U F m).ob X)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
