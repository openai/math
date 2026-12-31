module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionAPI

/-!
# Anisotropic perturbations

Satellite transport with native depths within one scene.
No bound on the closing frame is assumed here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

/-- Transport within a native tube, with buffer at most c times
the pole budget. -/
structure SatBounds {R : Roster} (S : Shape R) (c : ℝ) : Prop where
  pos : 0 < c
  perturb {F : FieldOver R.toGround} {C : Scene S F}
      {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      {x : C.Path A} {d : S.Depths} {b : ℝ} {N : ℕ}
      (hx : x.Harbor b N) (hd : d.Native)
      {z : A →ₐ[F.K] F.K} {w : C.Strings}
      (hw : C.Near (d + Shape.Depths.const (c*b)) (x.strings z) w) :
      ∃ y : C.Path A, y.Harbor b N ∧
        (∀ u, C.Near d (x.strings u) (y.strings u)) ∧
        y.strings z = w ∧ x.voltage = y.voltage

class SatAPI : Prop where
  bounds {R : Roster} (S : Shape R) : ∃ c, SatBounds S c
  perturb_flat {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
      {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      (x : C.FlatArc A) {d : S.Depths} (hd : d.Native)
      {z : A →ₐ[F.K] F.K} {w : C.Strings}
      (hw : C.Near d (x.strings z) w) :
      ∃ y : C.FlatArc A, (∀ u, C.Near d (x.strings u) (y.strings u)) ∧
        y.strings z = w

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
