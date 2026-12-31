module

public import OAI.NumberTheory.Langlands.WD.ClassDefs
public import OAI.NumberTheory.Langlands.WD.Map

/-!
# Scalar extension of classes of WD pairs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD.Class

variable {k l W : Type} [Field k] [Field l] [CharZero k] [CharZero l]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (x : Class k W)

/-- Extension along a homomorphism of fields. -/
def map (σ : k →+* l) : Class l W := (x.out.map σ).cl

variable (l)

/-- Scalar extension. -/
def baseChange [Algebra k l] : Class l W := (x.out.baseChange l).cl

end OAI.NumberTheory.Langlands.WD.Class
