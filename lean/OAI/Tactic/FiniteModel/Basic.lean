module

public import OAI.Tactic.SIMD.Basic

/-!
# Stage semantics for FiniteModel

FiniteModel compiles schemas of clauses from finite descriptions, for use in
the SAT certificates of particular fixed instances in the proof of the
Hadwiger–Nelson theorem.

In any semantic model of the rules at a given stage, the checked queries in `Stage.Check`
hold.
-/

@[expose] public section
namespace OAI.Tactic.FiniteModel

abbrev Lot := BitVec 32
abbrev Ix := BitVec 24
abbrev Row := BitVec 32

/-- A stage groups a family of goals into one logical context, allowing
different stages to use different ambient assumptions and parameters.

A `lot` fixes e.g. geometry parameters; `ix` groups session assumptions,
or records a cutoff up to which certain information is available.
Deductions can be re-used within an interval of `ix`. -/
structure Stage where
  lot : Lot
  ix : Ix
  /-- The monadic domain; unary predicate semantics can depend on a slot. -/
  Slot : Type
  has : Nonempty Slot
  simple : lot.msb = false → Subsingleton Slot

attribute [instance] Stage.has

namespace Stage

def In (s : Stage) (lo hi : Ix) : Prop :=
  lo ≤ s.ix ∧ s.ix ≤ hi

def All (s : Stage) (p : s.Slot → Prop) : Prop :=
  ∀ i, p i

def Want (s : Stage) (a b : s.Slot → Prop) : Prop :=
  ∃ i, a i → b i

def Rigid (s : Stage) (p : s.Slot → Prop) : Prop :=
  ∀ i j, p i ↔ p j

/-- Target a row family of results, mapping each row to a lot and ix. -/
def Check (s : Stage) (n : Row) (lot : Row → Lot) (ix : Row → Ix)
    (keep : Row → Prop) (q : Row → s.Slot → Prop) : Prop :=
  ∀ r, r < n → keep r → s.lot = lot r → s.ix = ix r → ∀ i, q r i

end Stage

/-- Bounded quantifiers on (possibly large) words; bounds exclusive on top. -/
def ExRange {w : Nat} (lo hi : BitVec w) (p : BitVec w → Prop) : Prop :=
  ∃ i, lo ≤ i ∧ i < hi ∧ p i

def AllRange {w : Nat} (lo hi : BitVec w) (p : BitVec w → Prop) : Prop :=
  ∀ i, lo ≤ i → i < hi → p i

/-- Marker grouping a subformula. Prevents flattening at this site. -/
def Gate (p : Prop) : Prop := p

end OAI.Tactic.FiniteModel
