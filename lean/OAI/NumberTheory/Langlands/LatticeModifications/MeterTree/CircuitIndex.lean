module

public import Mathlib.Data.Fintype.BigOperators

/-!
# Meter tree indexing

One packet of insertion tests (P4: saturation, jets; paired version also
allows normal comparison as in contact). A rooted private helper tree,
one carrier and B fresh helpers at each insertion, with all B+1 outputs
including the final carry continuing. In paired mode, two starter rows
instead of one; after the initial comparison they feed two independent
trees. Every new helper comes with its own partner to reproduce the
comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

structure MeterTree where
  b : ℕ
  N : ℕ
  pair : Bool

namespace MeterTree

variable (T : MeterTree)

abbrev B := 2 * T.b

/-- false (left), and for paired mode also true (right). -/
abbrev Lane := { b : Bool // b ≤ T.pair }

def left : T.Lane := ⟨false, Bool.false_le _⟩
def right (h : T.pair = true) : T.Lane := ⟨true, by simp [h]⟩

/-- Newest step at head. Length = node depth. none = follow carry. -/
abbrev Path := List (Option (Fin T.B))

/-- One insertion move. Slot order: zero first. -/
@[ext] structure Edge where
  lane : T.Lane
  path : T.Path
  short : path.length < T.N
  slot : Fin T.B
deriving DecidableEq

def edgeEquiv : (Σ n : Fin T.N,
    T.Lane × List.Vector (Option (Fin T.B)) n × Fin T.B) ≃ T.Edge where
  toFun
    | ⟨n, l, ⟨w, h⟩, j⟩ => ⟨l, w, h ▸ n.isLt, j⟩
  invFun
    | ⟨l, w, h, j⟩ => ⟨⟨_, h⟩, l, ⟨w, rfl⟩, j⟩
  left_inv := by rintro ⟨⟨n, hn⟩, l, ⟨w, h⟩, j⟩; have : w.length = n := h; subst n; rfl
  right_inv _ := rfl

instance : Fintype T.Edge := Fintype.ofEquiv _ T.edgeEquiv

/-- Starter (none) or fresh helper pool. Exactly the same lane(s)
physically, even if a partner isn't used in insertions. -/
abbrev Pool := Option T.Edge

abbrev Row := T.Pool × T.Lane

/-- Birth level (0 for starters). -/
def level : T.Pool → ℕ
  | none => 0
  | some e => e.path.length + 1

/-- Triangular tiers (including normal comparison). -/
def tier (r : T.Row) := 2 * T.level r.1 + r.2.val.toNat

def carryPool (l : T.Lane) : T.Path → T.Pool
  | [] => none
  | none :: w => carryPool l w
  | some j :: w => if h : w.length < T.N then some ⟨l, w, h, j⟩ else none

/-- Row supplying the carrier at a given node (intended for length ≤ N). -/
def carry (l : T.Lane) (w : T.Path) : T.Row := (T.carryPool l w, l)

variable {T}

def Edge.src (e : T.Edge) : T.Row := T.carry e.lane e.path
def Edge.dst (e : T.Edge) : T.Row := (some e, e.lane)

/-- Inspect rows via pool or via edge targeting them. -/
def feed : T.Row → Option T.Edge
  | (some e, l) => if e.lane = l then some e else none
  | (none, _) => none

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
