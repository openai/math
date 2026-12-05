module
public import OAI.Yamabe.Degree.GaugeDegree
import OAI.Yamabe.Degree.OrientedCobordism

namespace OAI

/-!
# Conservation along a transverse link
-/

set_option autoImplicit false

public section
noncomputable section

open Set Filter Function
open scoped Topology ContDiff
namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]
  {a : AffineAction G X} {b : SmoothRepresentation G Y}

/-- Compact isolated regular free quotient zeros have finite cardinality. -/
theorem OrientedEquation.finite
    {f : X → Y} {K : Set X} {o : OrientationField a f}
    (h : OrientedEquation a b f K o) (hr : RegularZero f K) :
    (a.orbitProjection '' K).Finite :=
  PathInvariance.valid_finite h hr

/-- Conservation along a transverse link with regular endpoints. -/
theorem SmoothPath.signedCount_eq
    {f : ℝ → X → Y} {K : ℝ → Set X} {o : ∀ t, OrientationField a (f t)}
    (h : SmoothPath a b f K o)
    (ht : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ K t,
      Surjective (fderiv ℝ (Function.uncurry f) (t,x)))
    (h0 : RegularZero (f 0) (K 0)) (h1 : RegularZero (f 1) (K 1)) :
    signedCount a (f 0) (K 0) (o 0) = signedCount a (f 1) (K 1) (o 1) :=
  PathInvariance.count_eq h ht h0 h1

end Yamabe.Degree

end

end

end OAI
