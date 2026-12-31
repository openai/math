module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Tape

/-!
# Tape and slot ports

Common notation for the construction of jets, both in a packet on the whole tape and
on a short slot at any width (Paper 2).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

inductive Port (L : ℝ) where
  | tape
  | slot (B : Box L)
  deriving Inhabited

namespace Port

instance : LE (Port L) where
  le
    | _, .tape => True
    | .tape, .slot _ => False
    | .slot B, .slot C => B ≤ C

@[simp] theorem le_tape (port : Port L) : port ≤ tape := by cases port <;> trivial
@[simp] theorem tape_not_le (B : Box L) : ¬ tape ≤ slot B := id
@[simp] theorem slot_le_slot {B C : Box L} : slot B ≤ slot C ↔ B ≤ C := Iff.rfl

instance : PartialOrder (Port L) where
  le_refl port := by cases port <;> simp
  le_trans := by
    rintro (_|_) (_|_) (_|_) <;> simp
    exact le_trans
  le_antisymm := by
    rintro (_|_) (_|_) <;> simp
    exact le_antisymm

variable (port port' : Port L) (t : Tape P L)

/-- Bundle at a port. -/
@[instance_reducible]
def S (w : ℝ) : R.Bundle :=
  match port with
  | .tape => t.T w
  | .slot B => t.S B w

/-- Widths allowed at this port. -/
def Valid (w : ℝ) : Prop :=
  match port with
  | .tape => 0 ≤ w
  | .slot _ => True

/-- Restriction, used when `port' ≤ port` and at a valid width. -/
def res (w : ℝ) : Mor (port.S t w).obj (port'.S t w).obj :=
  match port, port' with
  | .tape, .tape => aid _
  | .tape, .slot B => t.ev B w
  | .slot B, .slot C => t.res B C w
  | .slot _, .tape => 0

def rad (p : Nat.Primes) (w w' : ℝ) : Mor (port.S t w).obj (port.S t w').obj :=
  match port with
  | .tape => t.radT p w w'
  | .slot B => t.radS p B w w'

abbrev resG (w : ℝ) := (port.S t w).map (port'.S t w) (port.res port' t w)
abbrev radG (p : Nat.Primes) (w w' : ℝ) := (port.S t w).map (port.S t w') (port.rad t p w w')

abbrev ev (w : ℝ) : Mor (t.T w).obj (port.S t w).obj :=
  tape.res port t w

abbrev evG (w : ℝ) : Mor (t.T w).gen (port.S t w).gen :=
  (t.T w).map (port.S t w) (port.ev t w)

end Port
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
