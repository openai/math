module

public import OAI.CategoryTheory.Langlands.BiexactTensor
public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Tensor-exact categories with measured length
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac


/-- Biexact tensor compatible with length. -/
class TensorMeasured (C : Ac) [Abel C] [Tensor C] [Measured C] : Prop
    extends TensorExact C where
  len_tObj : ∀ X Y : C, len C (X ⊗ₒ Y) = len C X * len C Y
  len_tUnit' : len C (tUnit C) = 1

attribute [simp] TensorMeasured.len_tObj

export TensorMeasured (len_tObj)

@[simp]
theorem len_tUnit (C : Ac) [Abel C] [Tensor C] [Measured C] [TensorMeasured C] :
    len C (tUnit C) = 1 := TensorMeasured.len_tUnit'

/-- Arbitrary scaling of length is possible on the level of objects. -/
class AllLengths (C : Ac) [Abel C] [Measured C] : Prop where
  exists_len : ∀ r : ℝ, 0 ≤ r → ∃ X : C, len C X = r

end OAI.NumberTheory.Langlands
