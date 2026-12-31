module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor
public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Mist

/-!
# Rain: mistake-free implication at contacts and wells
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Ministry Custodian Supply Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Set (Offset S.n K)} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L} {r : PIT.Station I}
  {Q : Floor r h e}

structure Rain (Q : Floor r h e) : Prop where
  beats : Bay.Mist Q.D r.F Q.Z e.toAirspace.hill.Beats
  wells : ∀ C, Set.Finite C → ∃ t > 0,
    Bay.Mist Q.D (wing r s true).F (Q.raw true) (e.toAirspace.hill.Pledge C t)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
