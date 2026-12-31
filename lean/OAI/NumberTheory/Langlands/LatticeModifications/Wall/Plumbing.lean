module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc.Pool
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Play
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FlatArc

/-! # Layer points on flat arcs -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands
open AG _root_.CategoryTheory Space

class Plumbing (R : Roster) : Prop where
  unique {S : Shape R} {O : Layer S} : O.Valid →
    ∀ {F : FieldOver R.toGround} {D} (r : Reading D O) {t : unitBall F.K},
      0 < -Real.log ‖t‖ → ∀ p d, ∃! x, r.Arrived t p d x
  flat {S : Shape R} {O : Layer S} : O.Valid →
    ∀ {F : FieldOver R.toGround} {D} (r : Reading D O) {t : unitBall F.K},
      0 < -Real.log ‖t‖ → ∀ {C : Scene S F}
        {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
        [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
        (a : C.FlatArc A) (d : D.Stone),
        ∃ (B : R.Alg) (g : Spec B ⟶ O.space) (_ : PQPChart g)
          (x : B ⟶ (F.perf A).poolBall) (z : B ⟶ R.home),
          core.proj R.p _ (O.t.app (g.app x)) = (F.perf A).incl.poolBallMap t ∧
          ∀ e : A →ₐ[F.K] F.K,
            r.Arrived t (a.eval e).pilot d (g.app (x ≫ (F.eval e).poolBallMap)) ∧
            x ≫ (F.eval e).poolBallMap ≫ F.red = z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
