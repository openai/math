module

public import OAI.NumberTheory.Langlands.ParamArchDefs
public import OAI.NumberTheory.Langlands.MerUnits.Local

/-!
# Archimedean L- and gamma factors
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  (P : Param (LocalWeil K))

/-- Archimedean L-factor. -/
def archL : MerUnits := .ofShifts P.shifts

/-- Archimedean gamma factor with standard additive character (positive trace convention). -/
def archGamma : MerUnits :=
  MerUnits.const P.archEps * P.dual.archL.reflect 1 / P.archL

theorem ord_archGamma (s : ℂ) :
    P.archGamma.ord s = P.dual.archL.ord (1 - s) - P.archL.ord s := by
  rw [archGamma, MerUnits.ord_div, MerUnits.ord_mul, MerUnits.ord_const, zero_add,
    MerUnits.ord_reflect]

end OAI.NumberTheory.Langlands.Param
