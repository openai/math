module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Base

/-! # Basic properties of loyalty -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull

open _root_.CategoryTheory Emission PIT Supply
open scoped Ac

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T}

omit [Serre.Available] in
private lemma push_comp {C : Ac} [Abel C] {A B E : C} (f : A ⟶ B) (g : B ⟶ E)
    (X : Sb A) : Mor.push (f ≫ g) X = Mor.push g (Mor.push f X) :=
  Mor.seq_push ..

variable {S S' S'' : RollSheet P} {Q : Fee P} {u : Ticket P S}
  {v : Ticket P S'} {w : Ticket P S''}
  {i : deposit P S ≅ deposit P S'} {j : deposit P S' ≅ deposit P S''}

lemma Loyal.symm (h : Loyal P S S' i Q u v) :
    Loyal P S' S i.symm Q v u := by
  unfold Loyal at *
  rw [← h, ← push_comp]
  simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id]
  exact Mor.aid_push ..

lemma Loyal.trans (h : Loyal P S S' i Q u v)
    (k : Loyal P S' S'' j Q v w) :
    Loyal P S S'' (i ≪≫ j) Q u w := by
  unfold Loyal at *
  rw [← k, ← h, ← push_comp]
  simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]

open Oriel

omit [Serre.Available] in
private lemma same_of_push {C : Ac} [Abel C] {A B : C} (i : A ≅ B)
    (X : Sb A) (Y : Sb B) (h : Mor.push i.hom X = Y) :
    Same (X.incl.cat ≫ i.hom) Y.incl.cat := by
  let e : IsoA A B := ⟨i.hom,i.inv,i.hom_inv_id,i.inv_hom_id⟩
  have r : (X.incl ≫ₐ e.hom).range = Y.incl.range := by
    rw [Mor.range_seq,Sb.range_incl,Sb.range_incl]
    exact h
  have a := X.incl_monic.seq e.hom_monic
  let f := a.iso Y.incl_monic r
  exact ⟨⟨f.hom,f.inv,f.hom_inv,f.inv_hom⟩,(a.iso_hom Y.incl_monic r).symm⟩

omit [Serre.Available] in
private lemma ext_incl {H : Heart} {Y : Mint H} (h : Y.Good 1)
    {A : H.C} (X : Sb A) (u v : Y.up.obj X.obj ⟶ Y.up.obj X.obj)
    (e : u ≫ Y.up.map X.incl = v ≫ Y.up.map X.incl) : u = v :=
  ((h.exact.map_monic X.incl_monic).cancel
    (X := Y.lift X.obj) (f := Mor.heart u) (f' := Mor.heart v)).mp e


variable {Y : Mint P.heart}

private def entry (u : Ticket P S) (Y : Mint P.heart) (Q : Fee P) :=
  Y.up.map (u.wage Q).incl ≫ Y.up.map u.bridge.inv

private lemma Loyal.entry_same (h : Loyal P S S' i Q u v) :
    Same (entry u Y Q ≫ Y.up.map i.hom) (entry v Y Q) := by
  have k := ((same_of_push (u.bridge.symm ≪≫ i ≪≫ v.bridge) _ _ h).post v.bridge.inv).map Y.up
  simpa only [entry, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Functor.map_comp] using k

private lemma shows_iff {X Z : Y.metal.C.Obj} (f : X ⟶ Z)
    (ff : Z ⟶ Y.up.obj (deposit P S)) :
    Shows P Y S Q u f ff ↔ Same (f ≫ ff) (entry u Y Q) := by
  have e : entry u Y Q ≫ Y.up.map u.bridge.hom = Y.up.map (u.wage Q).incl := by
    rw [entry,Category.assoc,← Functor.map_comp,Iso.inv_hom_id,Y.up.map_id,Category.comp_id]
  rw [Shows,← e,← Category.assoc]
  exact ⟨Same.cancel _,fun h => h.post _⟩


lemma Loyal.same (h : Loyal P S S' i Q u v)
    {X X' Z Z' : Y.metal.C.Obj} {f : X ⟶ Z} {g : X' ⟶ Z'} {ff gg}
    (k : Same (f ≫ ff ≫ Y.up.map i.hom) (g ≫ gg)) :
    Shows P Y S Q u f ff ↔ Shows P Y S' Q v g gg := by
  rw [shows_iff,shows_iff]
  rw [← Category.assoc] at k
  exact ⟨fun e => (k.symm.trans (e.post _)).trans h.entry_same,
    fun e => Same.cancel (Y.up.map i.hom) ((k.trans e).trans h.entry_same.symm)⟩

lemma Loyal.saves (h : Loyal P S S' i Q u v) (y : Y.Good 1)
    {C : Type*} [Category* C] {F G : C ⥤ Y.metal.C.Obj} {M ff gg}
    (k : Saves F G M ff gg (Y.up.map i.hom))
    {X} (f : X ⟶ M) :
    Shows P Y S Q u (F.map f) ff ↔ Shows P Y S' Q v (G.map f) gg := by
  rw [shows_iff,shows_iff,k f (entry u Y Q)]
  · exact ⟨fun e => e.trans h.entry_same,fun e => e.trans h.entry_same.symm⟩
  · intro a b
    rw [entry,← Category.assoc,← Category.assoc,cancel_mono]
    exact ext_incl y _ a b

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
