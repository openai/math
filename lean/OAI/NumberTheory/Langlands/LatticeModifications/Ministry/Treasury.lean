module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Stationery
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Sealed.Seal
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Vetted
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Pinned.Pin

/-!
# Treasury theorem (interface)

Given

* the local settings with pair revenue squares and blends, also depot access;
* economics: the pressure inputs, bounds, probe law, and ultrafilter sale laws;

we have pre-month stability and movement (including comparison
between unary prices and their displayed pair screens), the
pricing prerequisites, and operating funds in **each** good frame.

In particular: validation of the annual cube actions; and
inheritance for unary agents, including detection and renewal
of the license in the Cube sense.

Further assembly in the form of appointments uses also
the geometric calibration and compatibility of sale and prices.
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

variable [Serre.Available.{0}]

structure Receives (Q : Floor r h e) (paint : Worth.Paint S r)
    (offers : e.O.Sale → Prop) (allows : Province l → Prop) : Prop where
  vetted : Q.Vetted allows
  economy : Q.Economy paint offers allows
  ci : r.U.CI
  pin : ∃ m, Clerk.Pinned r m
  bank : Clerk.Bank Q paint
  operational : Q.Operational paint
  sealed : Q.Sealed

lemma Receives.funded {Q : Floor r h e} {paint offers allows}
    (a : Q.Receives paint offers allows) : Q.Funded paint offers :=
  a.operational.funded a.economy

end Floor

class TreasuryKit : Prop where
  receives {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}
    {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
    {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
    [Serre.Available.{0}] {Q : Floor r h e} {paint : Worth.Paint S r}
    {offers : e.O.Sale → Prop} {allows : Province l → Prop} :
    Q.Vetted allows → Q.Economy paint offers allows → Q.Receives paint offers allows

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
