module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Spar
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Play

/-! # World transitions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall
open Shape

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}
variable {X : Type} (W : World C σ X)
         (ct : Y.Activation r C) (P : Y.Spar)

/-- Any two frames/vectors realizing a site are connected algebraically,
by an arrow in the spar with the evident actor. -/
def World.Compatible : Prop :=
  ∀ (d : D.Stone) {x f v f' v'}, W.has f v x → W.has f' v' x →
    ∀ {a : S.Actor ⊤ F.ring} (h : a.Fits ct.q),
      f.act ((C.clutch ct.scene).changeActor h) = f' →
        P.Connects (ct.pt d f v) (ct.pt d f' v') (Actor.lower le_top a)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
