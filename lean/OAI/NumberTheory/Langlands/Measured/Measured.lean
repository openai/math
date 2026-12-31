module

public import OAI.NumberTheory.Langlands.LMSRows
public import OAI.NumberTheory.Langlands.TensorMeasured
public import Mathlib.Algebra.Group.PUnit
public import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Canonical rows of a tensor category with measured length. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Canonical rows without grading: all objects of positive length.
Not an instance; use locally. -/
@[instance_reducible]
def Measured.rows (C : Ac) [Abel C] [Tensor C] [Measured C] [TensorMeasured C] :
    Rows C where
  Grade := PUnit
  Active _ X := 0 < Langlands.len C X
  active_one := (len_tUnit C).symm ▸ zero_lt_one
  active_mul {_ _ X Y} hx hy := (len_tObj X Y).symm ▸ mul_pos hx hy
  active_sum {_ X Y} hx hy := ((Langlands.len C).bip X Y).symm ▸ add_pos hx hy
  dim _ X := Langlands.len C X
  dim_pos := id
  dim_one := len_tUnit C
  dim_mul _ _ := len_tObj ..
  dim_sum _ _ := (Langlands.len C).bip ..
  dim_iso _ _ e := (Langlands.len C).iso e

end OAI.NumberTheory.Langlands

