module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Accelerator
public import OAI.NumberTheory.Langlands.ED.Code.Surface
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Curation
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Acceleration
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SurfaceTheory.SurfaceClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Random.API.Closure

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open Var Spindle ED Torsion Code
set_option autoImplicit false

variable [Phases] [Division] [TorsionData] [UnaryLaws]
variable [PhaseLaws] [TorsionLaws] [SurfaceLaws]


theorem Accelerator.proved : Accelerator := by
  have := Random.API.proved
  have := SurfaceTheory.proved
  have := curation
  exact accelerator

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
