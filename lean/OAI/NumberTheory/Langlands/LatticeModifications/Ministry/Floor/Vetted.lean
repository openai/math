module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Operating
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Depot

/-!
# Ground resources

Settings and era bookkeeping for the treasury.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

namespace Floor

structure Vetted (Q : Floor r h e) (allows : Province l → Prop) : Prop where
  operating : Q.Operating
  paid : Q.Paid
  bonus : Q.Bonus
  warehouses : Q.Warehouses allows

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
