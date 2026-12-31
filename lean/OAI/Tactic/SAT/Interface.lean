module

/-! # Logical interface to SAT entailment certificates -/

@[expose] public section

namespace OAI.Tactic.SAT

abbrev W := BitVec 32

/-- Literal codes: bit 0 for negation, bit 1 for local (non-global). -/
abbrev Lit := BitVec 32

def flip (l : Lit) : Lit := l ^^^ 1

def isLocal (l : Lit) : Bool := l.getLsbD 1

/-- An interpretation assigns a truth value to each literal at each slot,
with the indicated global literals constant across slots.

"Slot" here can be e.g. a phase; the interpretation is typically read off
from a putative coloring, perhaps after some additional choices have been
made. -/
structure Model where
  Slot : Type
  val : Slot → Lit → Prop
  neg : ∀ s l, val s (flip l) ↔ ¬ val s l
  constancy : ∀ s s' l, isLocal l = false → val s l → val s' l

/-- Row in a clause table. Refers to a run of consecutive
literals (possibly empty) in the associated literal table. -/
structure Row where
  /-- Active in contexts [lo, hi] inclusive. -/
  lo : W
  hi : W
  start : W
  len : W
  /-- When true, the clause is existential over slots.
  Normal (universal) clauses use false. -/
  goal : Bool
deriving Inhabited

structure Clauses where
  size : Nat
  row : Nat → Row
  lit : Nat → Lit

def Row.Active (r : Row) (k : W) : Prop :=
  r.lo ≤ k ∧ k ≤ r.hi

/-- We use BV addresses (modular addition) here. -/
def Row.Valid (r : Row) (lit : Nat → Lit) (M : Model) : Prop :=
  let P s := ∃ i : W, i < r.len ∧ M.val s (lit (r.start + i).toNat)
  if r.goal then ∃ s, P s else ∀ s, P s

def Holds (T : Clauses) (k : W) (M : Model) : Prop :=
  ∀ i, i < T.size → (T.row i).Active k → (T.row i).Valid T.lit M

def Entails (input output : Clauses) : Prop :=
  ∀ k M, Holds input k M → Holds output k M

end OAI.Tactic.SAT
