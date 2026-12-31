module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Rect
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.ULPlan.Sub

/-!
# Rectangular approximation along one ultrafilter

`stepBank` is the credit predicate of P4 pairing. Its defining condition
involves representatives in the component categories; this allows
*arbitrarily large* rectangular tests there.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open Filter

variable {I : Type} (U : UFrame I) (A : I → Ac.{0})
  [∀ i, Tensor (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]
  [∀ i, TensorMeasured (A i)] [Serre.Available.{0}]

/-- Rectangular approximation credit on a step wire pair. -/
def stepBank {X Y : (U.ranked A).cat} (W : Sb (X ⊗ₒ Y)) (e : ℝ) : Prop :=
  ∀ (w : ∀ i, Sb (X.rep i ⊗ₒ Y.rep i)), (U.ranked A).sub (X ⊗ₒ Y) w = W →
    ∀ d > e, ∀ᶠ i in U.f, RectApprox (w i) d

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
