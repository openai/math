module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Tempo
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Lane
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Decks

Papers 4/5 (`slow`, `transport`). A deck combines lanes at comparable
speeds and nested shapes, valid only if *all* designs scheduled before
*all* microscopic regimes; hence also any subdeck can be used. A tray
is the pointwise value of a deck, including its finite design parameters
and zooms but not the timing subdivision.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

structure Ticket where
  draft : Draft
  zoom : ℕ
  shape : Face
  name : ℕ
  deriving Inhabited, DecidableEq

def Ticket.lane (t : Ticket) : Lane := ⟨t.draft.n, t.name, t.shape⟩
def Ticket.eraseZoom (t : Ticket) : Ticket := {t with zoom := 0}

abbrev Tray := Finset Ticket

section
-- don't expose embedding proof dependencies
theorem embeddingAux : Nonempty ((ℕ ×ₗ ℕ ×ₗ ℕ) ↪o ℚ) := by
  have : Countable (ℕ ×ₗ ℕ ×ₗ ℕ) := inferInstanceAs (Countable (ℕ × ℕ × ℕ))
  exact Order.embedding_from_countable_to_dense _ _

def speedKey : (ℕ ×ₗ ℕ ×ₗ ℕ) ↪o ℚ := Classical.choice embeddingAux
end

namespace Tray

def eraseZoom (T : Tray) : Tray := T.image Ticket.eraseZoom

def Names (T : Tray) : Prop := Set.InjOn Ticket.name (T : Set Ticket)

def lookup (T : Tray) (l : ℕ) : Ticket :=
  Classical.epsilon fun t => t ∈ T ∧ t.name = l

def zoom (T : Tray) (l : ℕ) : ℕ := (T.lookup l).zoom

def kit (T : Tray) : Kit where
  tokens := T.biUnion fun t => t.lane.tokens
  key a := speedKey <| toLex (T.zoom a.lane, toLex (a.n, a.batch))

end Tray

structure Card {I : Type} (U : UFrame I) where
  tempo : Tempo U
  shape : Face
  name : ℕ
  deriving Inhabited

variable {I : Type} {U : UFrame I}

instance : LE (Card U) where
  le a b := a.tempo ≤ b.tempo ∧ a.shape ⊆ b.shape

instance : Preorder (Card U) where
  le_refl _ := ⟨le_rfl, Finset.Subset.refl _⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

def Card.ticket (a : Card U) (i : I) : Ticket :=
  ⟨a.tempo.design.seq i, a.tempo.regime.seq i, a.shape, a.name⟩

def Card.lane (a : Card U) (i : I) : Lane := (a.ticket i).lane

abbrev Deck (U : UFrame I) := Finset (Card U)

namespace Deck

def tray (D : Deck U) (i : I) : Tray :=
  D.image (fun a => a.ticket i)

def kit (D : Deck U) (i : I) : Kit :=
  (D.tray i).kit

structure Valid (D : Deck U) : Prop where
  names : Set.InjOn Card.name (D : Set (Card U))
  tempo : ∀ a ∈ D, a.tempo.Valid
  chain : ∀ a ∈ D, ∀ b ∈ D, a ≤ b ∨ b ≤ a
  sep : ∀ a ∈ D, ∀ b ∈ D, a.tempo.design.hi ≤ b.tempo.regime.lo

/-- Use a common face across the entire deck. Does not assert nonempty deck. -/
def Covers (D : Deck U) (F : Face) : Prop :=
  ∀ a ∈ D, F ⊆ a.shape

def First (D : Deck U) (a : Card U) : Prop :=
  a ∈ D ∧ ∀ b ∈ D, a ≤ b

def Last (D : Deck U) (a : Card U) : Prop :=
  a ∈ D ∧ ∀ b ∈ D, b ≤ a

/-- First card (least lane name on ties). -/
def first (D : Deck U) : Card U :=
  Classical.epsilon fun a => D.First a ∧ ∀ b, D.First b → a.name ≤ b.name

/-- Last card (least lane name on ties). -/
def last (D : Deck U) : Card U :=
  Classical.epsilon fun a => D.Last a ∧ ∀ b, D.Last b → a.name ≤ b.name

/-- Ordinary-test scale: before earliest microscopic regime. -/
def epoch (D : Deck U) : U.Epoch :=
  D.first.tempo.regime.lo

end Deck

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
