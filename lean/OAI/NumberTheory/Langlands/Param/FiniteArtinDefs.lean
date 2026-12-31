module

public import OAI.NumberTheory.Langlands.Param.FiniteDefs
public import OAI.NumberTheory.Langlands.FRep.SwanDefs

/-!
# Artin conductor for parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W]

/-- Swan conductor for a Weil representation. -/
def swan (A : Param W) : ℝ := A.rep.swan

/-- Local conductor exponent. -/
def artin (P : Param (W × SU2)) : ℝ :=
  (P.dim : ℝ) - P.eulerPart.dim + P.weilPart.swan

end OAI.NumberTheory.Langlands.Param
