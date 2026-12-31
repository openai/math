module
public import OAI.NumberTheory.Langlands.Reservoir.River.Sync
public import OAI.NumberTheory.Langlands.BUPSlide
public section
namespace OAI.NumberTheory.Langlands.Reservoir.River
open scoped Ac
open _root_.CategoryTheory DG
variable {I : Type} {R : River I} {U : UFrame I}
 {A B : DGCat.{0}} [Stable A] [Stable B]
 {s : Performance A (R.thread U)} {t : Performance B (R.thread U)}


lemma sync_slide (F : A.Obj ⥤ B.Obj) [F.Additive]
    (h : s.action.Slide t.action (acFunctor F)) : Sync s t F := by
  obtain ⟨e⟩ := h
  intro d X
  let x := A.triCat.pack X
  let b := R.bell U d
  refine ⟨(e.app x b.a).untri, ?_⟩
  have h := e.natural (aid x) b.g
  change t.action.map ((acFunctor F).map (aid x)) b.g ≫ₐ _ = _ at h
  rw [AF.map_aid] at h
  exact h

lemma sync_dslide {F : A ⟶ B}
    (h : s.action.DSlide t.action F) : Sync s t F.h :=
  sync_slide _ h.on_rep

end OAI.NumberTheory.Langlands.Reservoir.River
