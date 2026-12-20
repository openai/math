module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Laws
public import OAI.NumberTheory.RankCircuits.DeskTheory.Soil
public import OAI.NumberTheory.RankCircuits.DeskTheory.Graft
public import OAI.NumberTheory.RankCircuits.W.Rules

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Spectrum

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {S : Scene}

theorem harvest [PrismAPI] (pnt : PNT.Basic) (P : Setup K S) [Laws P] :
    Harvest P := by
  have := wapi_of_prism
  exact {
    high := fun _ _ s _ t => Fieldwork.high pnt s t
    highSub := Fieldwork.highSub pnt
    low := fun _ _ s _ t _ h => Fieldwork.low pnt s t h
  }

/-- Conditional on arena costs, local prism theory and PNT. -/
theorem bloom [PrismAPI] (pnt : PNT.Basic)
    {C : Config.Costs S K} (A : Arenas C) :
    ∃ P : Setup K S, Laws P ∧ Harvest P := by
  have := wapi_of_prism
  obtain ⟨P,l⟩ := exists_laws A
  exact ⟨P,l,harvest pnt P⟩

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
