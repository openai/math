module

public import OAI.NumberTheory.Langlands.ClosureHom.Open
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.GroupTheory.Index

/-!
# Finite maps between number fields
-/

@[expose] public noncomputable section

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

lemma OAI.NumberTheory.Langlands.RingHom.finite_of_numberField (f : K →+* L) : f.Finite :=
  letI := f.toAlgebra
  show Module.Finite K L by infer_instance

namespace OAI.NumberTheory.Langlands.ClosureHom

variable (f : ClosureHom K L)

lemma finite : f.base.Finite := RingHom.finite_of_numberField _

instance : f.galMap.toMonoidHom.range.FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient (H := (f.openRange f.finite).toSubgroup)

end OAI.NumberTheory.Langlands.ClosureHom
