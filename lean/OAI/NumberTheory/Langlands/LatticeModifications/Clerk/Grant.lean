module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Pinned.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Funded

/-! Wheel aura grant. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Supply Ministry

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

structure Grant [Serre.Available.{0}] (Q : Ministry.Floor r h e)
    (paint : Worth.Paint S r) (offers : e.O.Sale → Prop) : Prop where
  bank : Bank Q paint
  hue : Hue Q paint
  funded : Q.Funded paint offers
  aboard : Aboard r L
  pin : ∃ m, Pinned r m
  trim : r.trim = RoleSpare r.U
  starts : r.starts = fun _ => Tokens.Steps
  ci : r.U.CI
  pos : 0 < Worth.mass Ω Ω

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk
open PIT

class AuraKit : Prop where
  gives {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}
    {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
    {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
    [Serre.Available.{0}]
    {Q : Ministry.Floor r h e} {paint : Worth.Paint S r} {offers : e.O.Sale → Prop} :
    Grant Q paint offers → Aura Q paint

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
