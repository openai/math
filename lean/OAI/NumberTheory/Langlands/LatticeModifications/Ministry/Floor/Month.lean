module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Package
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Appointment

/-!
# Peak month at a picked sale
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
variable (Q : Floor v.wheel h e) (paint : Worth.Paint S v.wheel)
  (f : Frame Ω v.turret) (θ : e.O.Prices v.m.Q)

@[instance_reducible]
def month (k : v.Pick) (u : e.O.Sale) : Arena.Month (Q.envelope f θ) k where
  σ := S.clock.PeakPigment
  O := u.reprice
  price := ⟨θ.pigment,θ.read,θ.depth⟩
  q := Q.annual paint f k u

@[instance_reducible]
def appointment (u : v.Pick → e.O.Sale) : Arena.Appointment (Q.envelope f θ) where
  month k := Q.month paint f θ k (u k)

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
