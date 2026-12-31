module

public import OAI.NumberTheory.Langlands.Rack.Mark
public import OAI.NumberTheory.Langlands.Mean.Mass
public import OAI.NumberTheory.Langlands.Tits.TitsDefs

/-!
# Geometry of marked families

Uniform closure and null patching; segment interpolation; heating with
Busemann equality. No jointness hypothesis is needed since marking
quantifies over joint extensions.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Rack
universe u v

variable {C : Ac.{u}} [Tensor C] [Rows C] {Ω : Type v}

structure MarkGeo (J : JensenTest Ω) (S : LMS C) (g : Gens S Ω) : Prop where
  approx {A} {x : Ω → S A}
      (h : ∀ ε > 0, ∃ y, Mark J S g y ∧ ∀ s, dist (x s) (y s) ≤ ε) :
    Mark J S g x
  patch {A} {x y : Ω → S A} (hx : Mark J S g x) (by' : HasBound y)
      (hc : x J.center = y J.center) (he : ∀ᶠ s in J.source.ae, x s = y s) :
    Mark J S g y
  segment {A} {x y z : Ω → S A} (hx : Mark J S g x) (hy : Mark J S g y)
      (h : ∀ s, dist (x s) (z s) + dist (z s) (y s) = dist (x s) (y s))
      (hxz : (fun s ↦ dist (x s) (z s)) ∈ J.h)
      (hzy : (fun s ↦ dist (z s) (y s)) ∈ J.h) :
    Mark J S g z
  ray {A} (ξ : Ω → Tits (S A)) {d} (speed : ∀ s, dist (ξ s) 0 = d)
      {o x : Ω → S A}
      (ho : ∀ t : ℝ, 0 ≤ t → Mark J S g (fun s ↦ (ξ s).ray (o s) t))
      (hx : Mark J S g x)
      (hb : J.source (fun s ↦ (ξ s).busemann (o s) (x s)) =
        (ξ J.center).busemann (o J.center) (x J.center)) (t : ℝ) :
    Mark J S g (fun s ↦ (ξ s).ray (x s) t)

class MarkGeoAPI : Prop where
  result {C : Ac.{u}} [Tensor C] [Rows C] {Ω : Type v}
    {J : JensenTest Ω} {S : LMS C} {g : Gens S Ω} : MarkGeo J S g

end OAI.NumberTheory.Langlands.Rack
