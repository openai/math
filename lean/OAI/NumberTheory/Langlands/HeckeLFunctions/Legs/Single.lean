module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Legs

/-! # One leg -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

variable (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem Legs.single_one (x : Legs 1 E) : single 𝕜 0 (x 0) = x := by
  ext i
  rw [Subsingleton.elim i 0]
  exact (single_apply ..).trans (ite_eq_left rfl)

/-- Identify with one leg. -/
def Legs.once : E ≃ₗᵢ[𝕜] Legs 1 E where
  __ := (isingle 𝕜 0).toLinearMap
  invFun x := x 0
  left_inv x := (single_apply 𝕜 (0 : Fin 1) x 0).trans (ite_eq_left rfl)
  right_inv := single_one 𝕜
  norm_map' := (isingle 𝕜 0).norm_map

@[simp] theorem Legs.once_symm (x : Legs 1 E) : (once 𝕜).symm x = x 0 := rfl

@[simp] theorem Legs.once_apply (x : E) (i) : once 𝕜 x i = x := by
  exact (single_apply 𝕜 0 x i).trans (ite_eq_left (Subsingleton.elim ..))

end OAI.NumberTheory.Langlands.HeckeLFunctions
