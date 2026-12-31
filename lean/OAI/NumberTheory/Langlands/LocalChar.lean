module

public import OAI.NumberTheory.Langlands.ParamBasic
public import OAI.NumberTheory.Langlands.LocalWeil.Class
public import OAI.NumberTheory.Langlands.HeckeDefs

/-!
# Parameter of a character
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

/-- Parameter via geometric class map. -/
def toParam (χ : LocalChar K) : Param (LocalWeil K) :=
  Param.lineUnit (χ.comp (LocalWeil.classGeom K))

@[simp] theorem char_toParam (χ : LocalChar K) (w : LocalWeil K) :
    χ.toParam.char w = χ (LocalWeil.classGeom K w) := rfl

@[simp] theorem dim_toParam (χ : LocalChar K) : χ.toParam.dim = 1 :=
  Param.dim_lineUnit _

@[simp] theorem toParam_one : (1 : LocalChar K).toParam = 1 := rfl

@[simp] theorem toParam_mul (χ ψ : LocalChar K) :
    (χ * ψ).toParam = χ.toParam * ψ.toParam := rfl

@[simp] theorem dual_toParam (χ : LocalChar K) :
    χ.toParam.dual = (χ⁻¹).toParam :=
  Param.dual_lineUnit _

end OAI.NumberTheory.Langlands.LocalChar
