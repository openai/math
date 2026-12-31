module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Oscillator
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Core

/-!
# Oscillators as affine test rings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc

open CategoryTheory

variable {G : Ground} {F : FieldOver G} (Q : Osc F)

abbrev pool : G.Alg := CommAlgCat.of G.k Q.B

abbrev poolBall : G.Alg := CommAlgCat.of G.k Q.ball

instance : PerfectRing Q.pool G.p := Q.perf

instance : PerfectRing Q.poolBall G.p := inferInstanceAs (PerfectRing Q.ball G.p)

def intoPool : Q.poolBall ⟶ Q.pool := CommAlgCat.ofHom (IsScalarTower.toAlgHom G.k Q.ball Q.B)

lemma intoPool_injective : Function.Injective Q.intoPool :=
  Subtype.val_injective

/-- Norm of a scalar in the affine test ring. -/
abbrev pn (x : Q.pool) : ℝ := ‖(x : Q.B)‖

abbrev pnBall (x : Q.poolBall) : ℝ := ‖(x : Q.ball)‖

lemma pn_intoPool (x : Q.poolBall) : Q.pn (Q.intoPool x) = Q.pnBall x := rfl

namespace Hom

variable {Q} {Q' : Osc F} (f : Hom Q Q')

def poolMap : Q.pool ⟶ Q'.pool :=
  CommAlgCat.ofHom (f.app.restrictScalars G.k)

def poolBallMap : Q.poolBall ⟶ Q'.poolBall :=
  CommAlgCat.ofHom ({ f.ball with
    commutes' := fun x => Subtype.ext ((f.app.restrictScalars G.k).commutes x)
    } : Q.ball →ₐ[G.k] Q'.ball)


lemma poolBallMap_intoPool :
    f.poolBallMap ≫ Q'.intoPool = Q.intoPool ≫ f.poolMap := rfl

lemma pn_poolMap_le (x) : Q'.pn (f.poolMap x) ≤ Q.pn x :=
  f.bound x

end Hom
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Osc
