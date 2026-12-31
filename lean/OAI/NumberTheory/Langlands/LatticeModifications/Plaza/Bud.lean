module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Rose

/-!
# Station with narrower selection of directions

No change of common supplies. This is key also in the reverse livelihood
problem: a team starting on the smaller shape but wanting to compare
pairings on various larger shapes should be issued horizon supplies
sufficient for a common upper bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Single

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}

abbrev Vineyard.bud {q : Nat.Primes} {l : S.Scope q} {g : Rise l Unit}
    (v : Vineyard g) {G F : Face} (R : Rose v.θ G F) : Vineyard g :=
  { v with θ := R.tune }

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}] [Serre.Available.{0}] {W : Palace S} {I : Type} {U : UFrame I}

abbrev Station.bud (H : Station W U) {G F : Face} (R : Rose H.θ G F) : Station W U :=
  { H with site := H.site.bud R }

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
