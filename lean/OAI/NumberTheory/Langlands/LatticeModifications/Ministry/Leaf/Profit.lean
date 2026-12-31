module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Applicant

/-!
# Validity and heating after reservation

The calendar outcomes needed for issuing coupons, including for
applicants which are not ordinary marked buyers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak
open scoped Ac _root_.Topology
open Pillar (Annual)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Set (Offset S.n F)} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
variable {R : Turret} {u : e.O.Sale}

namespace Leaf

structure Profit (w : Leaf r e R) (Q : Floor r h e) (u : e.O.Sale) : Prop where
  usable : e.Usable u
  valid : (w.annual Q u).Valid
  reliable : (w.calendar Q u).Reliable
  bid {j B} : w.Applicant j B → (w.calendar Q u).Bid j B
  heats {j B} : w.Applicant j B → (w.calendar Q u).Heats j B

end Leaf
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
