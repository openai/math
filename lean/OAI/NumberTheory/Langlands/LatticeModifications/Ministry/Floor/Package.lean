module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Envelope
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Prices

/-!
# Peak package of raw quotations

The peak envelope on the spire floor. This packaging does not yet
require any month accounts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : Roster} {B : Wall.Shape r} {v : Arena B M}

namespace Floor
variable (Q : Floor v.wheel h e)

/-- Low/high price decoration. -/
def label (a : e.O.Fee) : Bool → e.O.Fee
  | false => a
  | true => Pillar.addC a Q.W

variable (f : Frame Ω v.turret) (θ : e.O.Prices v.m.Q)

/-- Envelope before selecting a pick. -/
@[instance_reducible]
def envelope : v.Envelope L where
  area := f.area
  pos := f.pos
  plate t m j x b :=
    Q.screen (e.coupon (f.n t) (f.mask t m) j
      (Q.label (θ.read (v.m.Q.costs.cost (qr x))) b))

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
