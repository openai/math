module

public import OAI.Tactic.FiniteModel.Low.Theory
public import OAI.Tactic.SAT.Interface

/-!
# Giving SAT semantics via a registry

A SAT variable maps to a predicate application. Local literals are
interpreted at the current slot; global literals at an arbitrary fixed
slot. Thus when matching a global literal against an application we
also need rigidity (or the singleton stage condition).
-/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Ground
open Low

structure App where
  id : Nat
  arg : Nat

/-- Map from variable index (literal sans low two bits) to application. -/
abbrev Registry := Nat → App

structure Setup where
  theory : Theory
  registry : Registry

/-- Fix stage, model of the theory, and a slot. -/
structure World (g : Setup) where
  s : Stage
  x : Model s
  ok : g.theory s x
  pin : s.Slot

theorem Here (a : Theory) : Low.Sub a a := fun _ _ h => h
theorem thereLeft (t a b : Theory) (h : Low.Sub t (join a b)) : Low.Sub t a :=
  fun s x u => (h s x u).1
theorem thereRight (t a b : Theory) (h : Low.Sub t (join a b)) : Low.Sub t b :=
  fun s x u => (h s x u).2

def negative (l : SAT.Lit) : Bool := l.getLsbD 0
def variableOf (l : SAT.Lit) := l.toNat >>> 2

private theorem sign_flip (l : SAT.Lit) : negative (SAT.flip l) = !negative l := by
  simp [negative, SAT.flip]

private theorem local_flip (l : SAT.Lit) : SAT.isLocal (SAT.flip l) = SAT.isLocal l := by
  simp [SAT.isLocal,SAT.flip]

private theorem variable_flip (l : SAT.Lit) : variableOf (SAT.flip l) = variableOf l := by
  simp [variableOf,SAT.flip,Nat.shiftRight_xor_distrib]

theorem signed_iff (a : Bool) {p q : Prop} (h : p ↔ q) :
    signed a p ↔ signed a q := by rw [h]

theorem signed_not (a : Bool) (p : Prop) : signed (!a) p ↔ ¬ signed a p := by
  cases a <;> simp [signed]

theorem signed_xor (a b : Bool) (p : Prop) :
    signed (a ^^ b) p ↔ signed a (signed b p) := by
  cases a <;> cases b <;> simp [signed]

def World.val {g} (w : World g) (i : w.s.Slot) (l : SAT.Lit) : Prop :=
  let a := g.registry (variableOf l)
  signed (negative l) (w.x a.id a.arg (cond (SAT.isLocal l) i w.pin))

def World.sat {g} (w : World g) : SAT.Model where
  Slot := w.s.Slot
  val := w.val
  neg := by
    intro i l
    unfold val
    rw [variable_flip, local_flip, sign_flip]
    exact signed_not ..
  constancy := by
    intro i j l h
    unfold val
    rw [h]
    exact id

end OAI.Tactic.FiniteModel.Ground
