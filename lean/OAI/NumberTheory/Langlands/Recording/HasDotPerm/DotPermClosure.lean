module

public import OAI.NumberTheory.Langlands.Recording.HasDotPerm.DotPermAPI
import OAI.NumberTheory.Langlands.Recording.SP.Main
import OAI.NumberTheory.Langlands.Separation.PermSeedProof
import OAI.NumberTheory.Langlands.Separation.Ease
import OAI.NumberTheory.Langlands.Separation.Ra

/-!
# Closure for HasDotPerm
-/

public section

namespace OAI.NumberTheory.Langlands.Recording

universe u

theorem HasDotPerm.proved : HasDotPerm.{u} := by
  exact @SP.dotPerm Separation.hasEase Separation.permSeedAPI Separation.hasRaCompare

end OAI.NumberTheory.Langlands.Recording
