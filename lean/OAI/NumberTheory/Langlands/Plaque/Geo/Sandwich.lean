module

public import OAI.NumberTheory.Langlands.Plaque.Geo

/-! Between ordinary and completed plaques. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Plaque.Geo
open Set

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D]

/-- Any extension of the plaque algebra that still requires null boundary.
Thus sets need no longer be measurable. -/
structure Sandwich (G : Geo J D H) (P : Plaques J D) : Prop where
  large {s} : G.Large s → s ∈ P.large
  null {s} : s ∈ P.large → G.μ (frontier s) = 0
  invariant {s} : s ∈ P.large → ∀ v, (G.blur · v) ⁻¹' s = s
  small {s} : s ∈ P.small ↔ s ∈ P.large ∧ IsCompact (closure s)
  mass (s) : P.μ s = G.μ.real s

lemma Matches.sandwich {G : Geo J D H} {P : Plaques J D} (h : G.Matches P) :
    G.Sandwich P where
  large := (h.large _).mpr
  null hs := ((h.large _).mp hs).null
  invariant hs := ((h.large _).mp hs).invariant
  small {_} := by
    rw [h.small, h.large]
    exact ⟨fun x => ⟨x.toLarge, x.compact⟩, fun x => ⟨x.1, x.2⟩⟩
  mass := h.μ

end OAI.NumberTheory.Langlands.Plaque.Geo
