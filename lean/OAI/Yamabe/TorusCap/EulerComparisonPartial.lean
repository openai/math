module

public import OAI.Yamabe.TorusCap.EulerComparisonSplit
public import OAI.Yamabe.Degree.GaugeDegree
public import OAI.Yamabe.Gauge.ActionOperations

namespace OAI

/-!
# Partial gauge fixing

For a gauge equation with symmetry group G, restrict to H and add
an equation `r = 0`. The leading symbol of the change in gauge condition
is directed by the split quotient p, in that the orbit derivative
of r is p modulo compact operators.
-/

set_option autoImplicit false

@[expose] public section

namespace Yamabe.TorusCap

open Yamabe.Gauge Yamabe.Degree Yamabe.Manifolds
open scoped ContDiff

variable {G H : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    {η : H →G G}
    {X Y V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {a : AffineAction G X} {b : SmoothRepresentation G Y} {σ : SmoothRepresentation H V}
    {f : X → Y} {r : X → V} {A : Set X} {i : ℤ}

structure PartialFixing (η : H →G G) (p : Lie G →L[ℝ] V) (a : AffineAction G X)
    (σ : SmoothRepresentation H V)
    (r : X → V) : Prop where
  split : SplitQuot η.dLie p
  intertwine (h : H) (ξ : Lie G) : p (Lie.Ad G (η h) ξ) = σ.lin h (p ξ)
  good : (a.pull η).Regular
  target : σ.CompactDerivative
  sm : ContDiff ℝ ∞ r
  equiv : Equivariant (a.pull η) σ r
  compact (x : X) : IsCompactOperator (fderiv ℝ r x ∘L a.velocity x - p)

end Yamabe.TorusCap

end

end OAI
