module

public import OAI.NumberTheory.Langlands.Recording.Shear
import OAI.NumberTheory.Langlands.Recording.Console.Shear
import OAI.NumberTheory.Langlands.Transverse.Stir.Mixer

/-! Closure module for `HasShear`. -/

namespace OAI.NumberTheory.Langlands.Recording

public theorem HasShear.proved : HasShear := by
  exact @Console.hasShear Transverse.Stir.hasMixer

end OAI.NumberTheory.Langlands.Recording
