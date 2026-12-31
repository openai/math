module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Syntax

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Scene _root_.CategoryTheory

variable {R : Roster}

/-- One exact-on-tap witness for a nearby scene.

We fix a residual badge, and allow a point whose reduction is
isomorphic to it via an actor but not further change of marking. We
want an approximation by a framed point whose data are given *exactly*
by the transverse formula. The approximation needn't be good deep
unless one of the strings agrees relatively deeply with the residual
lift.
-/
class DeputyLaw (S : Shape R) : Prop where
  appoint (b : Badge S R.home) (draw : R.meadow S.Rung ⟶ S.atlas ⊤)
    (zero : draw.app (Axle.zero S) = b.data) (isolated : Axle.Isolated b draw)
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : ℝ} (pos : 0 < s) (near : C.TagsNear (residual S F) s)
    (x : C.Framed) (red : x.pilot.badge.coast = b.coast)
    (r : ℝ) (pr : 0 < r) :
    ∃ (z : R.meadow S.Rung F.ring) (y : (residual S F).Framed),
      (R.meadow S.Rung).map F.red z = Axle.zero S ∧
      y.pilot.badge = b ∧ y.pilot.data = draw.app z ∧
      ∀ d, 0 < d → d ≤ s →
        (CrossNear (.const (r*d)) x.strings (b.coast.radio F) ∨
         CrossNear (.const (r*d)) y.strings (b.coast.radio F)) →
        CrossNear (.const d) x.strings y.strings

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
