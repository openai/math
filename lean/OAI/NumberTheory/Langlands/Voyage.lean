module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Buzzer

/-! ## Single-slot destination from raw special fibres, with relabeling -/

@[expose] public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

lemma GD.sameObj {k : Type} [CommRing k] {X Y : Space k}
    {G : GD X} {H : GD Y} {f g : X ⟶ Y} {F : G.Map H f} {F' : G.Map H g}
    (e : F.arr = F'.arr) : f = g :=
  Space.hom_ext fun _ x => ((G.edge_id x).push F).src.symm.trans (by rw [e]; simp)

end OAI.NumberTheory.Langlands.AG
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open CategoryTheory AG

variable {R : Roster} (S : Shape R) {l m s : ℕ∞}
    (h : S.Fits m l) (i : R.I)
    {w : List (Step R.n R.E)}

/-- Projection to all auxiliary panels. -/
def trimmings (h : S.Fits m l) : S.atlas l ⟶ S.auxiliary :=
  S.run h ≫ Space.prod.snd

lemma voyageRoom (hw : (S.profile i).word = w) (hs : S.throttle m = s) :
    uAtlas.Room w m s := by
  subst w s; exact S.room m i

def voyage (h : S.Fits m l) (i : R.I) (hw : (S.profile i).word = w) :
    S.atlas l ⟶ uAtlas R.p R.k R.σ w m :=
  hw ▸ (S.run h ≫ S.slot m i)

def voyageMap (hw : (S.profile i).word = w) (hs : S.throttle m = s) :
    GD.Map (S.gd l)
      (uAtlas.action R.p R.k R.σ (S.voyageRoom i hw hs)).gd (S.voyage h i hw) := by
  subst w s
  exact (S.runMap h).trans (S.slotMap m i)

lemma voyage_id :
    S.voyage h i rfl = S.run h ≫ S.slot m i := rfl

lemma voyageMap_id :
    S.voyageMap h i rfl rfl = (S.runMap h).trans (S.slotMap m i) := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
