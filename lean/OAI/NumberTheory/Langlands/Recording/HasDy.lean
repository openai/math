module

public import OAI.NumberTheory.Langlands.Recording.Read
import OAI.NumberTheory.Langlands.Recording.Console.Selector
import OAI.NumberTheory.Langlands.Transverse.Stir.Mixer

/-! Closure module for `HasDy`. -/

namespace OAI.NumberTheory.Langlands.Recording

public theorem HasDy.proved : HasDy := by
  exact @Console.hasDy Transverse.Stir.hasMixer

end OAI.NumberTheory.Langlands.Recording
