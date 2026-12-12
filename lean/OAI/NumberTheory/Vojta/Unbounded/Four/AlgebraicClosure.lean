module

public import OAI.NumberTheory.Transcendence.Basic

/-!
# Algebraic closure for theorem C

For C we fix an algebraic closure K of ℚ; we take curves over K,
and number fields inside K. For the algorithm's output we can view
elements of K as complex numbers using `toQbar`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open OAI.NumberTheory.Transcendence

/-- The type of complex algebraic numbers. -/
abbrev AlgebraicNumbers : Type := qbar

/-- The fixed algebraic closure. -/
def K : Type := AlgebraicNumbers

-- Keep the field data hidden alongside K.
@[implicit_reducible] def dataK : Field K := (inferInstance : Field qbar)
instance : Field K := dataK
instance : CharZero K := (inferInstance : CharZero qbar)
instance : IsAlgClosure ℚ K := (inferInstance : IsAlgClosure ℚ qbar)
instance : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ

def toQbar : K ≃ₐ[ℚ] qbar := AlgEquiv.refl

end OAI.NumberTheory.Vojta.Unbounded.Four
