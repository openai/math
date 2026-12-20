module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Crown
public import OAI.NumberTheory.RankCircuits.DeskTheory.Sensors

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Spectrum

/-- Conditional on arena costs and local W rules. -/
theorem exists_laws [WAPI] {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {C : Config.Costs S K} (A : Arenas C) :
    ∃ P : Setup K S, Laws P := by
  obtain ⟨k, ⟨E⟩⟩ := exists_estate A
  exact ⟨k.setup, @Laws.mk _ _ _ _ _ E.probing E.grading E.angular E.sensors⟩

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
