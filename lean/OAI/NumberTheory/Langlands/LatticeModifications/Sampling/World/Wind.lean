module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ArcTests
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Offer

/-!
# Waves in the world

Unlike a raw wave, we test only the short sweep arcs and the flat
families at constant selected reduction. Use also after all
remarkings (outside the model).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall
open AlgebraicGeometry.Langlands.Berk

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}

namespace World

open AlgebraicGeometry.Langlands

variable {X : Type} [MulAction R.JAll X] (W : World C σ X)
variable {ct : Y.Activation r C} (crest : Y.Crest ct) (s : Y.special.gd.Pixel)

structure Wind (w : S.Panel → ℝ) (u : X → EReal) : Prop where
  bound : ∃ c : ℝ, ∀ x, ↑c ≤ u x
  flat {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      {d : D.Stone} {a : C.FlatArc A} {v : F.FlatVec σ A} {g}
      (h : W.Test ct s d a v g) (i : R.JAll) (m : ℝ) :
    WPSHOn (inner F.K A) fun z => -clip m (u (i • g z))
  sweep {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y.special K T}
      (hb : Over b s) (j : Y.Chart b) :
    j.OnShort ct fun a =>
      ∀ {d}, d ∈ b.event r → ∀ {z x}, W.Through a d z x → ∀ i : R.JAll,
        ∃ g, W.Joined crest a d g ∧ g z = x ∧
          ∀ m, WPSHOn (inner F.K a.A)
            fun y => -clip m (u (i • g y) - ↑(a.path.current w y))

variable (vertical : Tariff Y D C) (Z : Set (Y.space F.ring)) (L : EPicR s.gd)

/-- Offer with curvature credentials. -/
structure Bid (d : D.Stone) (m : ℝ) (v : X → ℝ) : Prop where
  loc : W.Local ct Z d m v
  via :
    ∃ w α V u, vertical α V ∧ W.Wind crest s w u ∧
    (L - EPicR.pull s.map (Y.special.hrz (-S.signed w) + α) ∈ s.gd.weak) ∧
    ∀ {x f r}, W.has f r x → v x = clip m (u x + ↑(V d f r))

def counter : Booth D.plaques X where
  ball := W.ball
  safe := W.Safe ct s
  tape := W.Bid crest s vertical Z L

end World
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
