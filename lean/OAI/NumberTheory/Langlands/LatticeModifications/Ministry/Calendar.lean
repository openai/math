module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Leaf
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Aura

/-!
# Calendar for a pick of masks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak
open scoped Ac _root_.Topology
open Pillar (Annual)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
variable {R : Turret} {u : e.O.Sale}

def Frame.leaf (f : Frame Ω R) (e : Eagle s Ω)
    (paint : Worth.Paint S r) (k : R.Pick) : Leaf r e R where
  paint := paint
  area t := f.area t (k t)
  pos t := f.pos t _
  bill t j := e.coupon (f.n t) (f.spot k t) j

namespace Floor

variable (Q : Floor r h e) (paint : Worth.Paint S r) (f : Frame Ω R) (k : R.Pick)
variable (u : e.O.Sale)

abbrev calendar := (f.leaf e paint k).calendar Q u
abbrev annual := (f.leaf e paint k).annual Q u

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
