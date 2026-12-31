module

public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
public import OAI.NumberTheory.Langlands.HeckeDefs

import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.UOpsRoots

/-! The class of a unitary character. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.URep.Class

open Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℂˣ) (hu : χ.IsUnitary)

def lineUnit (hu : χ.IsUnitary) : Class G :=
  line ⟨(Units.coeHom ℂ).comp χ, Units.continuous_val.comp χ.continuous⟩ hu

@[simp] theorem dim_lineUnit : (lineUnit χ hu).dim = 1 := dim_line ..

@[simp] theorem char_lineUnit (g : G) : (lineUnit χ hu).char g = χ g := char_line ..

@[simp] theorem det_lineUnit (g : G) : (lineUnit χ hu).det g = χ g := by
  erw [lineUnit, det_line]; rfl

@[simp] theorem roots_lineUnit (g : G) : (lineUnit χ hu).roots g = {(χ g : ℂ)} := roots_line ..

end OAI.NumberTheory.Langlands.URep.Class
