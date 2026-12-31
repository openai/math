module

public import OAI.NumberTheory.Langlands.Recording.HasReadPerm.ReadPermAPI
import OAI.NumberTheory.Langlands.Recording.SP.Main
import OAI.NumberTheory.Langlands.Separation.PermSeedProof
import OAI.NumberTheory.Langlands.Separation.Ease
import OAI.NumberTheory.Langlands.Separation.Ra

/-!
# Closure for HasReadPerm
-/

public section

namespace OAI.NumberTheory.Langlands.Recording

universe u

theorem HasReadPerm.proved : HasReadPerm.{u} := by
  exact @SP.readPerm Separation.hasEase Separation.permSeedAPI Separation.hasRaCompare

end OAI.NumberTheory.Langlands.Recording
