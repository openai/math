module

public import OAI.Yamabe.TorusCap.DivisorCharacter
public import OAI.Yamabe.TorusCap.Divisor.DegreeTriangle
public import OAI.Yamabe.Gauge.ActionOperations
public import OAI.Yamabe.Degree.AbsoluteCount
import OAI.Yamabe.TorusCap.Divisor.ProductDegreeFormula

namespace OAI

/-!
# Abstract divisor law for Fredholm local degree
-/

set_option autoImplicit false

public section
noncomputable section

open Filter Set
open scoped Topology ContDiff
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Degree

namespace Yamabe.TorusCap.Divisor

variable
  {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : X → Y} {i : ℤ}

/-- Divisor law. The absolute degree for residual row `s*t` is a sum, up to
signs, of those for `s` and `t`. This includes that if one of the three degrees
is defined, then all are. -/
theorem product_degree
    {σ τ : G →G Circle} {s t : X → ℂ} {A : Set X}
    (hf : FredholmEquation a b f i)
    (es : Equivariant a (characterRepresentation σ) s) (hs : ContDiff ℝ ∞ s)
    (et : Equivariant a (characterRepresentation τ) t) (ht : ContDiff ℝ ∞ t)
    (h : IsolatedLocus a (fun x => (f x, s x * t x)) (zeros (fun x => (f x, s x * t x)) A)) :
    DegreeTriangle
      (absDegree? a (b.prod (characterRepresentation (σ * τ)))
        (fun x => (f x, s x * t x)) (zeros (fun x => (f x, s x * t x)) A))
      (absDegree? a (b.prod (characterRepresentation σ))
        (fun x => (f x, s x)) (zeros (fun x => (f x, s x)) A))
      (absDegree? a (b.prod (characterRepresentation τ))
        (fun x => (f x, t x)) (zeros (fun x => (f x, t x)) A)) :=
  degree_of_product hf es hs et ht h

end Yamabe.TorusCap.Divisor

end

end

end OAI
