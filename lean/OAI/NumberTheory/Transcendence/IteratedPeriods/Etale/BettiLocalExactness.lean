module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.PointMaps
public import OAI.NumberTheory.Transcendence.Lefschetz.TransportAlong
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Local exactness of Betti cohomology

On a pointed étale neighborhood one can lift any class in a fiber and
kill any class on the complex probe whose value at the point vanishes.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open AlgebraicGeometry CategoryTheory Cell

variable {K : Type} [Field K] {s : (Sp K).pt ℂ} {X : SchFT K}

structure PointedEtaleNeighborhood (x : X.pt s) where
  Y : SchFT K
  y : Y.pt s
  f : Y ⟶ X
  et : Etale f.hom
  d : C(Y.pt s, X.X.pt ℂ)
  w z : includeComplexFiber X (mapComplexFiber f z) = d z
  pt : d y = includeComplexFiber X x

attribute [instance] PointedEtaleNeighborhood.et

structure BettiLocalExactness (A : Cell (SFT X.X)) (R : Type) [Ring R] (i : ℤ)
    (x : X.pt s) : Prop where
  lift (a : A.HB (includeComplexFiber X x) R i) :
    ∃ t : PointedEtaleNeighborhood x, ∃ b : A.probeB t.d R i, A.evB R i _ _ t.pt b = a
  kill (b : A.probeB (includeComplexFiber X) R i) (_ : A.evB R i _ x rfl b = 0) :
    ∃ t : PointedEtaleNeighborhood x, A.resB R i _ _ (mapComplexFiber t.f) t.w b = 0

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
