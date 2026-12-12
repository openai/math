module

public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
public import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Detecting geometric properties with analytification — assembly interfaces
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Analytic

/-- Smoothness from an analytic parametrization spanning tangent. -/
class ParamSmooth : Prop where
  smoothAt {k : Type} [Field k] {X : Scheme.{0}}
    {π : X ⟶ Sp k} [LocallyOfFiniteType π] {s : (Sp k).pt ℂ} {x : π.An s}
    {M : Type} [TopologicalSpace M] [Plots M] {m : M} {n : ℕ}
    (hm : HasDim m n) (f : M → π.An s) (hf : HolAt f m) (e : f m = x)
    (hs : Function.Surjective (π.tgToTangent x ∘ dHol' f e)) :
    π.SmoothAt x.1.support

/-- Geometric connectedness from analytic fibers. -/
class GeometricConn : Prop where
  connected {S : Scheme.{0}} {k : Type} [Field k]
    (X : SFT S) (π : S ⟶ Sp k) [LocallyOfFiniteType π] (s : (Sp k).pt ℂ)
    (h : ∀ b : π.An s, ConnectedSpace (X.pt b.1)) :
    GeometricallyConnected X.π

/-- Connectedness propagates for smooth proper families. -/
class PropagateConnected : Prop where
  iff {X S : Scheme.{0}} (f : X ⟶ S) [Smooth f] [IsProper f]
    {B : Type} [TopologicalSpace B] [PreconnectedSpace B]
    (s : B → S.pt ℂ) (hs : Continuous s) (x y : B) :
    ConnectedSpace (f.An (s x)) ↔ ConnectedSpace (f.An (s y))

end OAI.NumberTheory.Transcendence.Analytic
