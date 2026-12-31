module

import OAI.NumberTheory.Langlands.TriCat.Thick
import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import OAI.NumberTheory.Langlands.DG.ShiftH
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.TriCat.Stable
import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Full faithfulness on generators

For a strict functor, full faithfulness from a fixed object is stable
when fixing a target; dually for varying target. Here one tests all degrees.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits
open scoped ZeroObject

variable {C D : Type*} [Category* C] [Category* D]

private lemma equiv_transport {X X' Y Y' : Type*} (e : X ≃ X') (d : Y ≃ Y')
    {f : X → Y} {g : X' → Y'} (comm : ∀ x, d (f x) = g (e x)) :
    Function.Bijective f ↔ Function.Bijective g := by
  rw [← d.bijective.of_comp_iff' f, show d ∘ f = g ∘ e from funext comm, e.bijective.of_comp_iff]

/-- Bijection on this hom. -/
def BijHom (F : C ⥤ D) (X Y : C) :=
  Function.Bijective (F.map (X := X) (Y := Y))

theorem bijHom_iso (F : C ⥤ D) {X Y X' Y'} (e : X ≅ X') (d : Y ≅ Y') :
    BijHom F X Y ↔ BijHom F X' Y' :=
  equiv_transport (Iso.homCongr e d) (Iso.homCongr (F.mapIso e) (F.mapIso d)) (by
    intro f
    change F.map e.inv ≫ F.map f ≫ F.map d.hom = F.map (e.inv ≫ f ≫ d.hom)
    rw [F.map_comp, F.map_comp])

theorem bijHom_op (F : C ⥤ D) (X Y : C) :
    BijHom F.op (Opposite.op X) (Opposite.op Y) ↔ BijHom F Y X :=
  equiv_transport (opEquiv ..) (opEquiv ..) (fun _ => rfl)


namespace TriCat

variable {C D : TriCat} (F : C ⥤ D) [F.Additive]
  (exactF : Exact F) {X Y Z X' Z' : C} (e : C.ext X Y Z)
  (s : C.susp X X') (t : C.susp Z' Z) (W : C)
include exactF e s t

private theorem five
    (hx : BijHom F W X) (hx' : BijHom F W X')
    (hz : BijHom F W Z) (hz' : BijHom F W Z') :
    BijHom F W Y := by
  obtain ⟨f,g,e⟩ := e
  constructor
  · obtain ⟨f',u⟩ := e.rot' t
    intro a b h
    obtain ⟨x,r⟩ := e.lift (k := a-b) (hz.1 (by simp [h]))
    obtain ⟨z,r'⟩ := (exactF u).lift (k := F.map x) (by simpa [← F.map_comp,r] using sub_eq_zero.mpr h)
    obtain ⟨z,rfl⟩ := hz'.2 z
    apply sub_eq_zero.mp
    rw [← r, ← hx.1 (show F.map (z ≫ f') = F.map x from by rw [F.map_comp,r']),
      Category.assoc, u.comp, comp_zero]
  · obtain ⟨g',u⟩ := e.rot s
    intro a
    obtain ⟨z,r⟩ := hz.2 (a ≫ F.map g)
    obtain ⟨b,r'⟩ := u.lift (k := z) (hx'.1 (by
      rw [F.map_comp,r, Category.assoc, (exactF u).comp, comp_zero, F.map_zero]))
    obtain ⟨x,w⟩ := (exactF e).lift (k := a - F.map b) (by
      rw [Preadditive.sub_comp, ← F.map_comp, r', r, sub_self])
    obtain ⟨x,rfl⟩ := hx.2 x

    exact ⟨(x ≫ f) + b, by rw [F.map_add, F.map_comp, w, sub_add_cancel]⟩

private theorem five_left
    (hx : BijHom F X W) (hx' : BijHom F X' W)
    (hz : BijHom F Z W) (hz' : BijHom F Z' W) :
    BijHom F Y W := by
  let : (show C.op ⥤ D.op from F.op).Additive := ⟨fun {_ _ _ _} => Quiver.Hom.unop_inj (F.map_add ..)⟩
  exact (bijHom_op ..).mp (five (C := C.op) (D := D.op) F.op exactF.op e.op t.op s.op (.op W)
    ((bijHom_op ..).mpr hz) ((bijHom_op ..).mpr hz') ((bijHom_op ..).mpr hx) ((bijHom_op ..).mpr hx'))

end TriCat

namespace DG.Strict

variable {C D : DGCat} (F : Strict C D)

/-- Full faithfulness tested on a pair. -/
def QPair (X Y : C.Obj) : Prop :=
  (F.map (X := X) (Y := Y)).QuasiIso

lemma QPair.bij {F : Strict C D} {X Y} (h : F.QPair X Y) : BijHom F.h X Y := h 0

theorem shift_test_r {X Y : C.Obj} {n} (s : C.Shift Y n) :
    Function.Bijective ((F.map (X := X) (Y := Y)).homology n) ↔
    BijHom F.h X s.obj :=
  equiv_transport (s.target X).toEquiv ((s.map F).target _).toEquiv (s.map_target X F)

theorem shift_test_l {X Y : C.Obj} {n} (s : C.Shift X (-n)) :
    Function.Bijective ((F.map (X := X) (Y := Y)).homology n) ↔
    BijHom F.h s.obj Y :=
  equiv_transport (s.source Y).toEquiv ((s.map F).source _).toEquiv (s.map_source Y F)


variable [Stable C]

theorem qpair_iff_r (X Y) :
    F.QPair X Y ↔ ∀ n, ∀ s : C.Shift Y n, BijHom F.h X s.obj :=
  ⟨fun h _ s => (F.shift_test_r s).mp (h _),
    fun h n => (F.shift_test_r (C.shift Y n)).mpr (h ..)⟩

theorem qpair_iff_l (X Y) :
    F.QPair X Y ↔ ∀ n, ∀ s : C.Shift X n, BijHom F.h s.obj Y :=
  ⟨fun h n s => (F.shift_test_l (s.cast (neg_neg n).symm)).mp (h _),
    fun h n => (F.shift_test_l (C.shift X (-n))).mpr (h ..)⟩

variable {F} {X Y : C.Obj}

lemma QPair.shift_r (h : F.QPair X Y) {n} (s : C.Shift Y n) : F.QPair X s.obj :=
  (F.qpair_iff_r ..).mpr fun _ t => (F.qpair_iff_r ..).mp h _ (s.trans t)
lemma QPair.shift_l (h : F.QPair X Y) {n} (s : C.Shift X n) : F.QPair s.obj Y :=
  (F.qpair_iff_l ..).mpr fun _ t => (F.qpair_iff_l ..).mp h _ (s.trans t)

lemma QPair.iso_r (h : F.QPair X Y) {Z} (e : Y ≅ Z) : F.QPair X Z :=
  (F.qpair_iff_l ..).mpr fun _ s =>
    (bijHom_iso F.h (.refl _) e).mp ((h.shift_l s).bij)


lemma QPair.iso_l (h : F.QPair X Y) {Z} (e : X ≅ Z) : F.QPair Z Y :=
  (F.qpair_iff_r ..).mpr fun _ s =>
    (bijHom_iso F.h e (.refl _)).mp ((h.shift_r s).bij)

variable (F)

lemma qpair_susp_r {Z} (s : C.triCat.susp Y Z) :
    F.QPair X Z ↔ F.QPair X Y := by
  let t := C.shift Y 1
  obtain ⟨e⟩ := s.iso t.susp
  exact ⟨fun h => (h.iso_r e).shift_r t.symm, fun h => (h.shift_r t).iso_r e.symm⟩

lemma qpair_susp_l {Z} (s : C.triCat.susp X Z) :
    F.QPair Z Y ↔ F.QPair X Y := by
  let t := C.shift X 1
  obtain ⟨e⟩ := s.iso t.susp
  exact ⟨fun h => (h.iso_l e).shift_l t.symm, fun h => (h.shift_l t).iso_l e.symm⟩

variable [Stable D]

lemma stable_qpair_r (W) : C.triCat.Stable (F.QPair W) := by
  refine .of_susp ?_ (fun s => F.qpair_susp_r s) (fun {X Y Z} e hx hz => ?_)
  · rw [F.qpair_iff_l]
    have z := F.exact.isZero (isZero_zero C.triCat)
    exact fun _ _ => ⟨fun _ _ _ => (isZero_zero C.triCat).eq_of_tgt ..,
      fun _ => ⟨0, z.eq_of_tgt ..⟩⟩
  obtain ⟨_,s⟩ := C.triCat.exists_susp X
  obtain ⟨_,t⟩ := C.triCat.exists_loop Z
  rw [F.qpair_iff_l]

  exact fun _ r => TriCat.five _ F.exact e s t _
    (hx.shift_l r).bij ((F.qpair_susp_r s).mpr (hx.shift_l r)).bij
    (hz.shift_l r).bij ((F.qpair_susp_r t).mp (hz.shift_l r)).bij

lemma stable_qpair_l (W) : C.triCat.Stable (fun X => F.QPair X W) := by
  refine .of_susp ?_ (fun s => F.qpair_susp_l s) (fun {X Y Z} e hx hz => ?_)
  · rw [F.qpair_iff_r]
    have z := F.exact.isZero (isZero_zero C.triCat)
    exact fun _ _ => ⟨fun _ _ _ => (isZero_zero C.triCat).eq_of_src ..,
      fun _ => ⟨0, z.eq_of_src ..⟩⟩
  obtain ⟨_,s⟩ := C.triCat.exists_susp X
  obtain ⟨_,t⟩ := C.triCat.exists_loop Z
  rw [F.qpair_iff_r]
  exact fun _ r => TriCat.five_left _ F.exact e s t _
    (hx.shift_r r).bij ((F.qpair_susp_l s).mpr (hx.shift_r r)).bij
    (hz.shift_r r).bij ((F.qpair_susp_l t).mp (hz.shift_r r)).bij


lemma stable_bij_l : C.triCat.Stable (fun X => ∀ Y, BijHom F.h X Y) := by
  refine (TriCat.stable_forall F.stable_qpair_l).congr (fun X => ?_)
  exact ⟨fun h Y => (h Y).bij, fun h Y => (F.qpair_iff_r X Y).mpr fun _ _ => h _⟩

lemma stable_bij_r : C.triCat.Stable (fun Y => ∀ X, BijHom F.h X Y) := by
  refine (TriCat.stable_forall F.stable_qpair_r).congr (fun Y => ?_)
  exact ⟨fun h X => (h X).bij, fun h X => (F.qpair_iff_l X Y).mpr fun _ _ => h _⟩

end DG.Strict
end OAI.NumberTheory.Langlands

