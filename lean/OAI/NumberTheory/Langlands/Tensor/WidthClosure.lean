module

public import OAI.NumberTheory.Langlands.Tensor.WidthAPI
import OAI.NumberTheory.Langlands.Tensor.Width.Assembly
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure

/-! # Closure for Width -/

public section
namespace OAI.NumberTheory.Langlands.Tensor

theorem widthAPI : WidthAPI := @Width.assembly placementAPI scoreAPI

end OAI.NumberTheory.Langlands.Tensor
