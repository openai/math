module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeCell
public import OAI.NumberTheory.Transcendence.Lefschetz.HB
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Comparison of cubical cells with pairs on Betti cohomology

The cell of a cube formed from a family's intersections computes
relative cohomology modulo the union of that family.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cube

class BettiPair : Prop where
  qiso {K : Type} [Field K] (s : (Sp K).pt ℂ)
    {ι : Type} [LinearOrder ι] [Fintype ι] (X : Cube ι ⥤ SchFT K)
    {Y : SchFT K} (j : Y ⟶ X.obj empty) [Mono j]
    (h : Factors X j)
    (hc : IsCartesian X)
    (hj : IsClosedImmersion j.hom)
    (hl : ∀ i, IsClosedImmersion (X.map (stop (one i))).hom)
    (hu : Set.range j.hom ⊆ ⋃ i, Set.range (X.map (stop (one i))).hom)
    (A : Type) [AddCommGroup A] :
    (Cell.pull (Betti.via (SFT.anFunctor s) A) (toPair X j h)).Qiso

end OAI.NumberTheory.Transcendence.Cube
