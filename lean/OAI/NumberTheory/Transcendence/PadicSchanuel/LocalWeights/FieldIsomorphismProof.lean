module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.FieldIsomorphism
import OAI.NumberTheory.Transcendence.Deep.Leading.Spot
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Complex and p-adic complex numbers as ℚ-algebras

Promote the existing ring equivalence to an equivalence over ℚ using
the uniqueness of the rational algebra map.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

public theorem ComplexPadicIsomorphism.holds : ComplexPadicIsomorphism := fun p _ =>
  ⟨(Deep.Leading.cp_equiv p).some.symm.toRatAlgEquiv⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
