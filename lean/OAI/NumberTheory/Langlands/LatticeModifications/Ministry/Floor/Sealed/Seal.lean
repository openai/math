module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Stable
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Stock

/-!
# Comparison at unary tolls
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

/-- Stock for any allocation of whole slots, and wheel comparison with a wing.
The two screens in `sale` are exactly the joint price and the priced wing's plate. -/
structure Sealed (Q : Floor r h e) : Prop where
  stock (Z) : Fissure.Stock r L Z
  sale (d : Bool) (w : Qty) {b} : e.P.O.Valid b →
    Fissure.Sale r w {s.slot d} (Q.screen (e.toll d b))
      ((Q.unary d).annual.plate 0 b)
  zero (w : Qty) : OrdLE r w ⊤ (Q.screen 0)

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
