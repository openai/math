module

public import OAI.NumberTheory.Langlands.TriCat.StableOrth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TriCat


/-!
Images of stable predicates.
-/

open CategoryTheory Limits
open scoped ZeroObject

variable {C D : TriCat} {F : C ⥤ D} [F.Full]

/-- Image up to isomorphism. -/
def image (F : C ⥤ D) (p : C → Prop) (Y : D) : Prop :=
  ∃ X, p X ∧ Nonempty (F.obj X ≅ Y)

/-- A full exact functor has stable image. -/
theorem Stable.image {p} (h : C.Stable p) (ex : Exact F) :
    D.Stable (image F p) := by
  refine .of_susp ?_ ?_ ?_
  · exact ⟨0,h.zero,⟨(ex.isZero (isZero_zero _)).iso (isZero_zero _)⟩⟩
  · intro X Y s
    constructor
    · rintro ⟨Y,hy,⟨i⟩⟩
      obtain ⟨X,t⟩ := C.exists_loop Y
      exact ⟨X,(h.susp t).mp hy, ((t.map ex).of_iso (.refl _) i).iso' s⟩
    · rintro ⟨X,hx,⟨i⟩⟩
      obtain ⟨Y,t⟩ := C.exists_susp X
      exact ⟨Y,(h.susp t).mpr hx, ((t.map ex).of_iso i (.refl _)).iso s⟩
  · rintro X Y Z e ⟨X,hx,⟨i⟩⟩ ⟨Z,hz,⟨j⟩⟩
    obtain ⟨W,s⟩ := C.exists_loop Z
    obtain ⟨f,g,t⟩ := (e.of_iso i.symm (.refl _) j.symm).rot' (s.map ex)
    obtain ⟨f,rfl⟩ := F.map_surjective f
    obtain ⟨Y,_,t'⟩ := C.cone f
    exact ⟨Y,h.right t'.ext ((h.susp s).mp hz) hx,
      ((ex t').cone_iso t).nonempty⟩

theorem Exact.stable_essImage (ex : Exact F) : D.Stable F.essImage :=
  (stable_true.image ex).congr (fun _ => exists_congr fun _ => iff_of_eq (true_and _))

variable [F.Faithful]

theorem Exact.reflect_tri (ex : Exact F) {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (t : D.tri (F.map f) (F.map g)) : C.tri f g := by
  obtain ⟨Z,g',t'⟩ := C.cone f
  obtain ⟨i,e⟩ := (ex t').cone_iso t
  refine t'.of_iso (.refl _) (.refl _) (F.preimageIso i) (by simp) ?_
  apply F.map_injective
  simpa using e

theorem Exact.reflect_ext (ex : Exact F) {X Y Z}
    (t : D.ext (F.obj X) (F.obj Y) (F.obj Z)) : C.ext X Y Z := by
  obtain ⟨f,g,t⟩ := t
  obtain ⟨f,rfl⟩ := F.map_surjective f
  obtain ⟨g,rfl⟩ := F.map_surjective g
  exact ⟨_,_,ex.reflect_tri t⟩

end OAI.NumberTheory.Langlands.TriCat
