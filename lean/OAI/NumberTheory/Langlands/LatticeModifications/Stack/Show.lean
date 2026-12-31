module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Wide
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Strong
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Roster
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Compose
import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Production

/-!
# Anchor statement in an arithmetic deployment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Filter Anchor ArithmeticIntersections Arith

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]

/-- Anchor recovery, with uniform variants. -/
def Show (W : Atrium S) [W.Physical] (D : Daylight S) : Prop :=
  ∀ (p : Nat.Primes), S.Strong p → ∀ l : S.Scope p,
    Law (roster W p) l D ∧ Wide (roster W p) l D

variable [Serre.Available.{0}] [HaveLocale]

lemma deliver (W : Atrium S) [W.Physical] {D : Daylight S}
    {p : Nat.Primes} {l : S.Scope p}
    (ink : Spark (roster W p) l D)
    (recov : Recovery (W.fleet p) l D) :
    Law (roster W p) l D ∧ Wide (roster W p) l D := by
  have h : Law (roster W p) l D := law ink (fun e => ⟨W.singer p e,rfl⟩) recov
  exact ⟨h,h.wide⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
