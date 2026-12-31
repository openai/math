module

public import OAI.NumberTheory.Langlands.Recording.FlexExtension
import OAI.NumberTheory.Langlands.Recording.FlexProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Split.Closure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

namespace OAI.NumberTheory.Langlands.Recording

open ArithmeticIntersections

public theorem hasFlexExtension : HasFlexExtension := by
  exact flex_of_split Split.existence

end OAI.NumberTheory.Langlands.Recording
