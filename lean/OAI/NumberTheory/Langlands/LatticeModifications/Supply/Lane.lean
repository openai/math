module

public import Mathlib.Data.Finset.Powerset
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Usage

/-!
# Lanes

Each lane (in a kit) provides fresh words. Weights and budgets have
no physical significance, only ensuring flexibility of use. Batch
capacity designed to vastly outnumber all possible tokens at
earlier batches, so it suffices to regulate last batch used.

Lanes supply all roles through design size; e.g., seed and tester
roles are chosen disjointly. Nothing special about the role numbers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

structure Lane where
  n : ℕ
  name : ℕ
  shape : Face
  deriving Inhabited, DecidableEq

namespace Lane

def addr (l : Lane) (batch role : ℕ) : Addr :=
  ⟨l.n, l.name, batch, role⟩

def onSlots (l : Lane) (S : Finset ℕ) : Lane :=
  {l with shape := l.shape.onSlots S}

open Finset in
/-- Syntactic universe up to design size, used to budget capacity. -/
def pool (n : ℕ) : Finset Lane :=
  let colors : Finset Col := ((range (n+1)) ×ˢ (range (n+1)))
  (range (n+1)).biUnion fun m =>
    (range (n+1)).biUnion fun name =>
      colors.powerset.image fun F => ⟨m,name,F⟩

section make

variable (l : Lane) (b r : ℕ)

def step (c : Col) (i : ℕ) : Token :=
  ⟨l.addr b r, c.1, .step c.2, i⟩

def dust (s : ℕ) (i : ℕ) : Token :=
  ⟨l.addr b r, s, .dust (l.shape.onSlots {s}), i⟩

def mark (c : Col) (low : Bool) (i : ℕ) : Token :=
  ⟨l.addr b r, c.1, .mark c.2 low, i⟩

open Finset in
def makeCell (k : ℕ) : Tokens :=
  (l.shape.biUnion fun c => (range (k*l.n.factorial)).image (l.step b r c)) ∪
  (l.shape.slots.biUnion fun s => (range k).image (l.dust b r s)) ∪
  (l.shape.biUnion fun c => (range l.n).image (l.mark b r c false) ∪
    (range l.n).image (l.mark b r c true))

def makeBatch (l : Lane) (b k : ℕ) : Tokens :=
  (Finset.range (l.n+1)).biUnion fun r => l.makeCell b r k

end make

/-- All possible use through design size n, batches strictly before b. -/
def history : ℕ → ℕ → Tokens
  | 0, _ => ∅
  | b+1, n =>
     history b n ∪
     (pool n).biUnion fun l => l.makeBatch b (4*((history b l.n).card+l.n+1))

def capacity (l : Lane) (b : ℕ) : ℕ :=
  4*((history b l.n).card+l.n+1)

def cell (l : Lane) (b r : ℕ) : Tokens :=
  l.makeCell b r (l.capacity b)

def batch (l : Lane) (b : ℕ) : Tokens :=
  l.makeBatch b (l.capacity b)

def tokens (l : Lane) : Tokens :=
  (Finset.range (l.n+1)).biUnion l.batch

end Lane

namespace Kit

/-- Lane is fully stocked. -/
def Has (K : Kit) (F : Face) (l : Lane) : Prop :=
  l.tokens ⊆ K.tokens ∧ F ⊆ l.shape

/-- A lane cofinal in speed. -/
structure Leads (K : Kit) (F : Face) (l : Lane) : Prop where
  has : K.Has F l
  le : ∀ t ∈ K.tokens, t.addr.n ≤ l.n
  before : ∀ t ∈ K.tokens, ∀ s ∈ l.tokens, t.addr.batch < s.addr.batch → K.score t < K.score s

/-- Controls all other stocks too, so can compensate any used word. -/
structure Heads (K : Kit) (F : Face) (l : Lane) : Prop extends K.Leads F l where
  covers : ∀ t ∈ K.tokens, ∃ l' ∈ Lane.pool l.n, l'.shape ⊆ l.shape ∧ t ∈ l'.tokens

end Kit

variable {I : Type}

open Filter

def Growing (U : UFrame I) (l : I → Lane) : Prop :=
  Tendsto (fun i => (l i).n) U.f atTop

def Leading (U : UFrame I) (K : I → Kit) (F : Face) (l : I → Lane) : Prop :=
  Growing U l ∧ ∀ᶠ i in U.f, (K i).Leads F (l i)

def Heading (U : UFrame I) (K : I → Kit) (F : Face) (l : I → Lane) : Prop :=
  Growing U l ∧ ∀ᶠ i in U.f, (K i).Heads F (l i)

/-- A permanent marker for comparisons (after any usage).
No cofinality condition if slots empty. -/
structure FinalMarker (U : UFrame I) (K : I → Kit) (F : Face) (m : I → Marker) : Prop where
  valid : ∀ᶠ i in U.f, (m i).For F ∧ (m i).word ⊆ (K i).tokens
  roleSpare : RoleSpare U (fun i => (m i).word)
  later : ∀ A : I → Tokens, Spare U A → (∀ᶠ i in U.f, A i ⊆ (K i).tokens) →
    ∀ᶠ i in U.f, (K i).Before (A i) (m i).word

open Classical in
def Face.name (F : Face) (s : ℕ) : ℕ :=
  if h : ∃ k, (s,k) ∈ F then Nat.find h else 0

def Lane.marker (l : Lane) (F : Face) (b r : ℕ) : Marker where
  addr := l.addr b r
  slots := F.slots
  name := F.name

/-- Standard permanent marker from a leading lane. -/
def Lane.last (l : Lane) (F : Face) : Marker :=
  l.marker F l.n 0

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
