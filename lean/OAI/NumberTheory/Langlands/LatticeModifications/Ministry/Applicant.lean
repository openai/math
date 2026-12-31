module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Leaf

/-!
# Year applicants

Includes the ordinary marked buyers, and allows unmarked steady
"solo-address" buyers for which the coupons are also needed.
The geometry check is at the limiting widths.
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

/-- Ordinary-test slack, allowing return to the wheel from year-wide tests. -/
structure Slack (r : PIT.Station I) : Prop where
  pad : 1 < r.pad
  trim (Y) : RoleSpare r.U Y → r.trim Y

abbrev temp (r : PIT.Station I) (A : I → Tokens) :=
  r.temper (fun i => (A i).width)

structure Customer (r : PIT.Station I) (A : R.Year I → Tokens) : Prop where
  attained : (wide R r).Attained (fun y => (A y).width) (temp (wide R r) A)
  steady : ∀ᶠ t in R.U.f, Period.Steady r (A ∘ Prod.mk t)
  solo : ∀ᶠ t in R.U.f, (∃ x m, OrdMark r x (A ∘ Prod.mk t) m) ∨
    (∀ᶠ i in r.U.f, ∃ c, ∀ b ∈ A (t,i), (b : Supply.Token).addr = c)

namespace Leaf
variable (w : Leaf r e R)

abbrev pigment (j : R.Aperture) (A : R.Year I → Tokens) :=
  w.shape (temp (wide R r) A, j)

structure Applicant (j : R.Aperture) (A : R.Year I → Tokens) : Prop
    extends Customer r A where
  pos : 0 < Drift.limitHom _ j
  wide : e.O.wide (w.pigment j A)

/-- Three applicants in a heating test. The left (earlier post in
the test) carries a marker. -/
structure Mates (k : R.Aperture) (A : R.Year I → Tokens)
    (j : R.Aperture) (B C : R.Year I → Tokens) : Prop where
  left : w.Applicant k A
  right : w.Applicant j B
  product : w.Applicant (k+j) C
  marked : ∃ m x, OrdMark (Ministry.wide R r) x A m ∧ Annual.Later (Ministry.wide R r) A B C m

end Leaf
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
