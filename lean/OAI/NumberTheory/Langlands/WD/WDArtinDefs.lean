module

public import OAI.NumberTheory.Langlands.WD.WDEulerDefs
public import OAI.NumberTheory.Langlands.FRep.SwanDefs

/-!
# Artin conductor for Weil–Deligne pairs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W]
  [WeilDegree W] [UpperRam W]

/-- Local conductor exponent. -/
def artin (D : WD k W) : ℝ :=
  (D.r.dim : ℝ) - D.eulerPart.dim + D.r.swan

/-- Local conductor exponent. -/
def Class.artin (x : Class k W) : ℝ := x.out.artin

end OAI.NumberTheory.Langlands.WD
