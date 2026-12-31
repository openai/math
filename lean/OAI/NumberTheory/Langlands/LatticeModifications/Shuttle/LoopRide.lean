module

public import OAI.NumberTheory.Langlands.DG.Stem.Bay.Ride
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.FilmView
public import OAI.NumberTheory.Langlands.DG.SwapDiag

/-!
# Applying a family to diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG


open DGCat

variable {K : Shape} {A B C : DGCat.{0}}

lemma enhVert (F : Enh A B) (j : K.Obj) :
    (vert B j).enh.comp (F.post K) = F.comp (vert A j).enh := by
  rw [Strict.enh_comp,Obj.vert_post]

lemma postStop (F : Enh A (K ⤇ B)) (j : K.Obj) (L : Shape) :
    (((vert B j).enh.comp F).post L).h =
      (F.post L).h ⋙ ((vert B j).post L).h := by
  rw [Obj.comp_post,Strict.enh_post,Obj.comp_h,Strict.enh_h]

/-- Apply across a diagram and exchange the directions. -/
def loopRide (F : Enh A (K ⤇ B)) (L : Shape) :
    (L ⤇ A).Obj ⥤ (K ⤇ L ⤇ B).Obj :=
  (F.post L).h ⋙ (swapDiag L K B).h

variable (F : Enh A (K ⤇ B)) (L : Shape)

lemma loop_vert (j : K.Obj) :
    loopRide F L ⋙ (vert (L ⤇ B) j).h =
      (((vert B j).enh.comp F).post L).h := by
  rw [loopRide,Functor.assoc, ← Strict.comp_h, vert_swap, postStop]

lemma loop_point (i : L.Obj) :
    loopRide F L ⋙ ((vert B i).post K).h = (vert A i).h ⋙ F.h := by
  rw [loopRide, Functor.assoc, ← Strict.comp_h, post_vert_swap, postVert]

lemma loop_bill (i : L.Obj) (J : Enh B C) :
    loopRide F L ⋙ ((J.comp (vert B i).enh).post K).h =
      ((vert A i).h ⋙ F.h) ⋙ (J.post K).h := by
  rw [Obj.comp_post, Obj.comp_h,Strict.enh_post,Strict.enh_h, ← Functor.assoc,loop_point]

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
