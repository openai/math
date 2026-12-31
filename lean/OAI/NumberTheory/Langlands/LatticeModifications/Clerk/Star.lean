module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Desk.Famous
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Coffer

/-! Wheel speakers are famous. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

open LongBridge

variable [Serre.Available.{0}] (Q : Ministry.Floor r h e)

/-- Coffer film cut at an individual. -/
abbrev viewCut := filmCut r (dial Q) Q.screen

lemma viewCut_eq (a : Client M) : viewCut Q a = (window Q).ballad a := rfl

lemma hear_eq (a : Client M) (u : s.Pair → ℝ) :
    heard r a (Q.screen u) = (window Q).screens a u := rfl

variable {Q}
variable [PrintingKit] {paint : Worth.Paint S r}

lemma Bank.famous {a : Client M} {x m c} (B : Bank Q paint)
    (v : Speaking r x a m c) :
    (window Q).Famous a (c/Q.W) :=
  ⟨B.listens_speaking v,B.wind.dial_valid⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
