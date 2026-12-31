module

public import OAI.NumberTheory.Langlands.Price.RelationAPI
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
public import OAI.NumberTheory.Langlands.DG.Strictify
import OAI.NumberTheory.Langlands.Price.PairDisk.PairDiskFF
import OAI.NumberTheory.Langlands.Price.PairDiskTransfer
import OAI.NumberTheory.Langlands.DG.Collage
import OAI.NumberTheory.Langlands.DG.Tw
import OAI.NumberTheory.Langlands.DG.Linear
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.DG.Quasi
import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

/-!
# Pairing relation principle

After strictification, factor through the rectangular collage. There is
no change to the cross-Hom bimodule. Its category of twisted complexes
gives a common stable ambient enhancement, reducing to the previous
fully faithful case.
-/

namespace OAI.NumberTheory.Langlands.Price

open _root_.CategoryTheory DG

section
variable {C D : DGCat.{0}} {A : DGCat} [Stable C] [Stable D] [Stable A]
    [Deformation]

private lemma via {B : DGCat.{0}} (F : DG.Strict C B) (G : DG.Strict D B)
    (u : F.QFF) (v : G.QFF)
    {T : DGCat.{0}} [Stable T] (i : DG.Strict B T) (a : i.QFF)
    {L : C.Obj ⥤ A.Obj} {M : D.Obj ⥤ A.Obj}
    (h : PairLike (C := C.triCat) (D := D.triCat) L M F.h G.h) :
    PairDisk (A := A.triCat) (C := C.triCat) (D := D.triCat) L M := by
  have := u.full
  have := u.faithful
  have := v.full
  have := v.faithful
  have := a.full
  have := a.faithful
  have e := (i.comp F).exact
  have g := (i.comp G).exact
  rw [Strict.comp_h] at e g
  exact (PairDisk.of_ff e g).of_like (h.trans (PairLike.post _ _ i.h (fun _ _ => a.bijective ..)))

omit [Stable A] [Deformation] in
private lemma cross {B : DGCat.{0}} (F : DG.Strict C B) (G : DG.Strict D B)
    (H : DG.Strict B A)
    (b : ∀ X Y, Function.Bijective (@H.map (F.obj X) (G.obj Y))) :
    PairLike (C := C.triCat) (D := D.triCat) F.h G.h (H.comp F).h (H.comp G).h := by
  rw [Strict.comp_h, Strict.comp_h]
  apply PairLike.post
  intro X Y
  change Function.Bijective (fun x => H.h.map x)
  simp_rw [← Strict.arr_eq]
  exact Chain.quasiIso_of_bijective _ (b X Y) 0

open Collage in
private lemma strict (F : DG.Strict C A) (G : DG.Strict D A) :
    PairDisk (A := A.triCat) (C := C.triCat) (D := D.triCat) F.h G.h := by
  refine via (left F G) (right F G) ?_ ?_ (tw.ι _)
    (fun _ _ => Chain.quasiIso_of_bijective _ (tw.ι_bijective ..)) ?_
  · exact fun _ _ => Chain.quasiIso_id _
  · exact fun _ _ => Chain.quasiIso_id _
  · have h := cross (left F G) (right F G) (fold F G) (fun _ _ => Function.bijective_id)
    rw [fold_left,fold_right] at h
    exact h.symm

end

public theorem pairPropagation [Deformation] [StrictifyLaw] : PairPropagation := by
  intro C D A _ _ _ P Q F G
  obtain ⟨B,p,L,_,ep,⟨i⟩⟩ := F.strictify
  obtain ⟨T,q,M,_,eq,⟨j⟩⟩ := G.strictify
  have ii := underlyingIso i
  have jj := underlyingIso j
  rw [DGCat.Obj.comp_h, Strict.enh_h, Strict.enh_h] at ii jj
  have := ep.isEquivalence
  have := eq.isEquivalence
  refine (PairDisk.of_pre (A := A.triCat) (F := F.h) (G := G.h) p.exact q.exact
    ((strict L M).of_like (PairLike.iso ii jj))).propagate ?_ P Q
  exact ((PairDisk.inverseExact p.exact).comp (L.exact.of_iso ii.symm)).of_iso
    (Functor.isoWhiskerRight p.h.asEquivalence.counitIso F.h)

public theorem proveRelationAPI [Deformation] [StrictifyLaw] : RelationAPI :=
  relation_of_pair pairPropagation pairPropagation

end OAI.NumberTheory.Langlands.Price
