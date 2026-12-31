module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Decks under a face

For supplying verdicts (agenda, active-face scenes, etc.) it is
useful to allow a deck whose cards have various shapes, under one
permitted palette. Such a deck always has a common nonempty face.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck

variable {I : Type} {U : UFrame I} {d e : Deck U} {F G : Face}

/-- Deck under a face. -/
structure Under (d : Deck U) (F : Face) : Prop where
  valid : d.Valid
  nonempty : d.Nonempty
  shape : ∀ a ∈ d, a.shape.Nonempty
  sub : ∀ a ∈ d, a.shape ⊆ F

lemma Under.mono (h : d.Under F) (i : F ⊆ G) : d.Under G :=
  { h with sub := fun a ha => (h.sub a ha).trans i }

lemma Under.subset (h : d.Under F) (i : e ⊆ d) (he : e.Nonempty) : e.Under F :=
  ⟨h.valid.sub i, he, fun a ha => h.shape a (i ha), fun a ha => h.sub a (i ha)⟩

lemma Under.common (h : d.Under F) : ∃ G : Face, G.Nonempty ∧ d.Covers G :=
  ⟨_, h.shape _ (h.valid.first_mem h.nonempty), fun _ ha => (h.valid.first_le ha).2⟩

lemma Under.covered (h : d.Under F) (hc : d.Covers G) : G ⊆ F := by
  obtain ⟨a, ha⟩ := h.nonempty
  exact (hc _ ha).trans (h.sub a ha)

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck
