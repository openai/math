module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Image

/-!
# Supply tokens

Papers 4/5 (comparison-models, vacuum, transport). For bookkeeping
we name the tokens by concrete, self-identifying addresses; work
with *nominal widths*, lending themselves to exact rational
bookkeeping even in comparisons where the actual widths carry
tiny compulsory fees; and keep slots and colors in a single ambient
space, using pointwise extension by zero. A word is just a finite
set of tokens.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

/-- Color (first coordinate is the slot). -/
abbrev Col := ℕ × ℕ

abbrev Face := Finset Col

def Face.slots (F : Face) : Finset ℕ :=
  F.image Prod.fst

def Face.onSlots (F : Face) (S : Finset ℕ) : Face :=
  F.filter fun c => c.1 ∈ S

def Face.supports {X : Type*} [Zero X] (F : Face) (x : Col → X) : Prop :=
  ∀ c, c ∉ F → x c = 0

structure Addr where
  /-- Design size -/
  n : ℕ
  lane : ℕ
  batch : ℕ
  role : ℕ
  deriving DecidableEq, Inhabited

def mesh (n : ℕ) : ℚ := (n.factorial : ℚ)⁻¹

inductive TokenKind
  /-- positive mesh step, single color -/
  | step (name : ℕ)
  /-- minus one in a set of colors of the slot (the creating lane's shape) -/
  | dust (shape : Face)
  /-- Marker in a single color. 'Low' marks reserved for bank comparisons. -/
  | mark (name : ℕ) (low : Bool := false)
  deriving DecidableEq, Inhabited

structure Token where
  addr : Addr
  slot : ℕ
  kind : TokenKind
  idx : ℕ
  deriving DecidableEq, Inhabited

def Token.width (t : Token) (c : Col) : ℚ :=
  if c.1 = t.slot then
    match t.kind with
    | .step k => if c.2 = k then mesh t.addr.n else 0
    | .dust F => if c ∈ F then -1 else 0
    | .mark .. => 0
  else 0

abbrev Tokens := Finset Token

namespace Tokens

def width (A : Tokens) (c : Col) : ℚ :=
  ∑ t ∈ A, t.width c

def onSlots (A : Tokens) (S : Finset ℕ) : Tokens :=
  A.filter fun t => t.slot ∈ S

/-- Fits the slot and mark constraints of the face. -/
def Fits (A : Tokens) (F : Face) : Prop :=
  (∀ t ∈ A, t.slot ∈ F.slots) ∧
  (∀ t ∈ A, ∀ k l, t.kind = .mark k l → (t.slot,k) ∈ F)

/-- Permitted for ordinary usage (no low bank). -/
def Regular (A : Tokens) : Prop :=
  ∀ t ∈ A, ∀ k, t.kind ≠ .mark k true

/-- Positive steps only. -/
def Steps (A : Tokens) : Prop :=
  ∀ t ∈ A, ∃ k, t.kind = .step k

end Tokens

/-- Marker selection, one mark in each indicated slot. -/
structure Marker where
  addr : Addr
  slots : Finset ℕ
  name : ℕ → ℕ
  idx : ℕ := 0
  low : Bool := false
  deriving Inhabited

namespace Marker

def token (m : Marker) (s : ℕ) : Token :=
  ⟨m.addr, s, .mark (m.name s) m.low, m.idx⟩

def word (m : Marker) : Tokens :=
  m.slots.image m.token

def onSlots (m : Marker) (S : Finset ℕ) : Marker :=
  {m with slots := m.slots ∩ S}

def reserve (m : Marker) (j : ℕ) : Marker :=
  {m with low := true, idx := j}

/-- Regular across the *whole* face (word regular follows). -/
def For (m : Marker) (F : Face) : Prop :=
  m.slots = F.slots ∧ m.low = false ∧ m.word.Fits F

end Marker

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
