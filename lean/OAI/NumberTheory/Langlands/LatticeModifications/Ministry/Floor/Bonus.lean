module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceRetag

/-!
# Additional raw pose pricing

Independent of peak mask and Eagle in the actual shoot. Unary pricing on
raw poses retags to unary provincial pricing.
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

variable (Q : Floor r h e)

abbrev fstSlot (s : Spire l) (d : Bool) (z : s.Pair) : s.q.Pair := if d then z.2 else z.1

abbrev rawBook (d : Bool) := Q.almanac Q.raw (fstSlot s) d

/-- Changing site on all poses. -/
def Relabel {U : UFrame I} {g : I → Mirror.Gear} {X : Type*} {Y : Type*}
    {B : ∀ i, (g i).N}
    (f : X → Y) (x : Register U g X B) (y : Register U g Y B) : Prop :=
  y = x.retag (fun i p => f ((x.acct i).stall.tag p))

structure Bonus : Prop where
  print (d : Bool) : (Q.rawBook d).Print r Q.D Q.c
  same (d : Bool) : Q.Same (wing r s d).F (Q.raw d)
  mixed (d : Bool) : Q.Mixed d (Q.raw d) (fstSlot s d)
  labels (d : Bool) {A : Badges} : A.slots = {s.slot d} →
    ∀ V, Relabel (e.P.site s.q) ((Q.raw d).wallet V A) ((Q.uni d).wallet V A)

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
