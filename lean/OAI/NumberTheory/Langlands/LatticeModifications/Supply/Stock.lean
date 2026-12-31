module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Lane

/-!
# Refill API

A lane always has room for further words. We work in marked comparisons
with one further slot ("billing"), often before the chosen markers
without compromising future freshness.

`WellStocked` is the combinatorial condition used throughout, in addition
to lane properties at certain comparisons (injection along scanner deck
inclusions).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

variable {I : Type}

open Filter

/-- Token design sizes all go to infinity uniformly. -/
def Inflating (U : UFrame I) (K : I → Kit) : Prop :=
  ∀ k, ∀ᶠ i in U.f, ∀ t ∈ (K i).tokens, k ≤ t.addr.n

/-- Low marks in reserve for comparisons between high marks. -/
def Kit.LowMarks (K : Kit) : Prop :=
  ∀ a s k i, (⟨a,s,.mark k false,i⟩ : Token) ∈ K.tokens →
    ∀ j < a.n, (⟨a,s,.mark k true,j⟩ : Token) ∈ K.tokens

/-- An early lane, with steps preceding every marker. -/
structure Kit.Starts (K : Kit) (F : Face) (l : Lane) : Prop where
  has : K.Has F l
  le : ∀ t ∈ K.tokens, ∀ r ≤ l.n, K.key (l.addr 0 r) ≤ K.key t.addr

def Opening (U : UFrame I) (K : I → Kit) (F : Face) (l : I → Lane) : Prop :=
  Growing U l ∧ ∀ᶠ i in U.f, (K i).Starts F (l i)

structure WellStocked (U : UFrame I) (K : I → Kit) (F : Face) : Prop where
  inflating : Inflating U K
  lowMarks : ∀ᶠ i in U.f, (K i).LowMarks
  has_heading : ∃ l, Heading U K F l
  has_opening : ∃ l, Opening U K F l

def HasRole (U : UFrame I) (r : I → Set ℕ) : Prop :=
  ∃ j : ℕ, ∀ᶠ i in U.f, j ∈ r i

/-- Syndetic supply of roles (uniform). -/
def ManyRoles (U : UFrame I) (r : I → Set ℕ) : Prop :=
  ∃ k, ∀ᶠ i in U.f, ∀ n, ∃ j ∈ r i, n ≤ j ∧ j ≤ n+k

/-- Aligned on a lane's mesh. -/
def Aligned (n : ℕ) (x : ℚ) : Prop :=
  ∃ z : ℤ, x = (z : ℚ) * mesh n

/-- Affordable target width in active coordinates, on mesh, eventually
bounded by the design size in absolute value. Need not be expansive. -/
structure Wallet (U : UFrame I) (F : Face) (l : I → Lane) (y : I → Col → ℚ) : Prop where
  current : ∀ᶠ i in U.f, F.supports (y i)
  grid : ∀ᶠ i in U.f, ∀ c, Aligned (l i).n (y i c)
  bound : ∀ᶠ i in U.f, ∀ c, |y i c| ≤ ((l i).n : ℚ)

/-- Batch or role index usable on a lane (gated as always). -/
def Pocket (U : UFrame I) (l : I → Lane) (s : I → ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ᶠ i in U.f, s i + f (l i).n ≤ (l i).n

/-- Eligibility of a drawer (`lane.cell b j`). Drawer itself not a
`Usage` in general: it includes low marks. Any subword eligible at
face and regular will have usage. -/
structure Drawer (U : UFrame I) (K : I → Kit) (F : Face) (l : I → Lane)
    (r : I → Set ℕ) (b j : I → ℕ) : Prop where
  lane : ∀ᶠ i in U.f, (K i).Has F (l i)
  batch : Pocket U l b
  role : Pocket U l j
  mem : ∀ᶠ i in U.f, j i ∈ r i

namespace Lane

open Finset in
/-- Positive width increment: step tokens extracted along an interval. -/
def bar (l : Lane) (b j : ℕ) (x y : Col → ℚ) : Tokens :=
  l.shape.biUnion fun c =>
    (Ico ⌊x c * l.n.factorial⌋₊ ⌊y c * l.n.factorial⌋₊).image (l.step b j c)

/-- A non-marker ammunition box: selected subword in the given slots
achieving desired signed width if possible. -/
def ammo (l : Lane) (b j : ℕ) (F : Face) (x : Col → ℚ) : Tokens :=
  Classical.epsilon fun A : Tokens =>
    A ⊆ l.cell b j ∧ A.Fits F ∧ (∀ t ∈ A, ∀ k d, t.kind ≠ .mark k d) ∧ A.width = x

end Lane

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
