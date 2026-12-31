module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BG
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Play
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Follows

/-!
# Arcs on a deck
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Shape

section
variable {G : Ground} {F : FieldOver G}

abbrev Osc.bar (Q : Osc F) : G.Alg := CommAlgCat.of G.k Q.B

instance (Q : Osc F) : PerfectRing Q.bar G.p := by
  change PerfectRing Q.B _; infer_instance

def Osc.Hom.bar {Q Q' : Osc F} (f : Q.Hom Q') : Q.bar ⟶ Q'.bar :=
  CommAlgCat.ofHom (f.app.restrictScalars G.k)

end
section
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {Q : Osc F} {C : Scene S F}

def Scene.MerTune.raw (x : C.MerTune Q) : S.atlas ⊤ Q.bar :=
  (S.fullAtlasEquiv Q.bar).symm (Matrices.map Witt.WB.witt x.data)

end

namespace Deck

open AlgebraicGeometry.Langlands

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type} (Y : Deck O σ)
  {D : CFF.FunctionField R.k} {T : Finset D.Places}

/-- Affine parameterization of part of a background. -/
structure Chart (b : BG Y.special D T) where
  algebra : R.Alg
  gens : Finset algebra
  span (g : algebra) : ∃ n : ℕ, g ^ (R.p ^ n) ∈ Algebra.adjoin R.k (gens : Set algebra)
  render : Y.space algebra
  bg : algebra ⟶ D.Reg T
  lift : Y.space.map bg render = Y.spIncl.app b.main.pt

namespace Chart

variable {Y} {b : BG Y.special D T}
  {W : Setting R} {r : Reading W O} {F : FieldOver R.toGround} {C : Scene S F}

/-- A meromorphic-frames arc with chart coordinates over the
Banach algebra following the background through depth δ.
No condition on curve dimension or leg lengths here. -/
structure Arc (j : Y.Chart b) (ct : Y.Activation r C) (U : Finset D.Places) (δ : ℝ) where
  A : Type
  [normed : NormedCommRing A]
  [algebra : NormedAlgebra F.K A]
  [ultra : IsUltrametricDist A]
  [complete : CompleteSpace A]
  [affinoid : Affinoid F.K A]
  [nontrivial : Nontrivial A]
  sub : T ⊆ U
  Γ : CFF.Frame F.K U A
  path : C.Path A
  y : j.algebra ⟶ (F.perf A).bar
  follows : path.Follows b.backdrop Γ sub δ
  param :
    ((core.proj R.p _ (Y.t.app (Y.space.map y j.render))) : (F.perf A).B) =
      algebraMap F.K _ ct.t
  raw :
    O.base.app (Y.map.app (Y.space.map y j.render)) =
      (S.forget le_top).app path.tune.raw
  close (g) : g ∈ j.gens →
    ‖(y g : (F.perf A).B) - F.evalReg D Γ sub (j.bg g)‖ ≤ Real.exp (-δ)

namespace Arc
attribute [instance] normed algebra ultra complete affinoid nontrivial

variable {j : Y.Chart b} {ct : Y.Activation r C} {U : Finset D.Places} {δ : ℝ}
  (x : j.Arc ct U δ)

abbrev Spot := x.A →ₐ[F.K] F.K

def point := Y.space.map x.y j.render

def spot (z : x.Spot) : Y.space F.osc.bar := Y.space.map (F.eval z).bar x.point

def Through (z : x.Spot) (d : W.Stone) (f : C.Framed) (v : F.Vec σ) : Prop :=
  x.path.evalTune z = (Scene.Tune.ofFramed f).mer ∧
  x.spot z = Y.space.map
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k (unitBall F.K) F.K)) (ct.pt d f v)

end Arc

end Chart

structure Crest {W : Setting R} {r : Reading W O} {F : FieldOver R.toGround} {C : Scene S F}
    (ct : Y.Activation r C) where
  friend {D : CFF.FunctionField R.k} {T : Finset D.Places} {b : BG Y.special D T}
    {j : Y.Chart b} {U : Finset D.Places} {δ : ℝ} (x : j.Arc ct U δ)
    (z : x.Spot) (d : W.Stone) (f : C.Framed) (v : F.Vec σ) : Prop

end Deck
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
