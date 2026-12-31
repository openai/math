module

public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Reality
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.GuildProof

/-! Closure of the representation laws. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

public theorem haveRep : HaveRep := by
  exact ⟨fun S => {
    split := S.isW_solved
    det := S.recipe_det
    rational := fun g => ⟨_, (S.recipe_rat g).symm⟩
    recognition := S.recipe_recognition
    guild := S.recipe_guild
    level := S.recipe_level
    proper := S.recipe_proper
    real_congr := S.recipe_real_congr
    real_embedding := S.recipe_embed
    bound := S.recipe_bound
  }⟩

end OAI.NumberTheory.Langlands.LatticeModifications
