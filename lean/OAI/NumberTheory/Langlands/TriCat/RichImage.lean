module

public import OAI.NumberTheory.Langlands.TriCat.TriBiprod

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TriCat


open CategoryTheory Limits

/-!
Image with fullness on maps out.
-/

variable {C D : TriCat} (F : C ⥤ D)

def Out (X : C) : Prop :=
  ∀ Y, Function.Surjective (F.map (X := X) (Y := Y))

def RichImage (T : D) : Prop :=
  ∃ X, Nonempty (F.obj X ≅ T) ∧ Out F X

variable {F} (h : Exact F) [F.ReflectsIsomorphisms]

omit [F.ReflectsIsomorphisms] in
theorem Out.iso {X X' : C} (x : Out F X) (i : X ≅ X') : Out F X' := by
  intro Y u
  obtain ⟨v,e⟩ := x Y (F.map i.hom ≫ u)
  exact ⟨i.inv ≫ v, by rw [F.map_comp,e,← Category.assoc,← F.map_comp]; simp⟩

theorem RichImage.out {X} (x : RichImage F (F.obj X)) : Out F X := by
  obtain ⟨Y,⟨i⟩,y⟩ := x
  obtain ⟨v,e⟩ := y X i.hom
  have : IsIso (F.map v) := by rw [e]; infer_instance
  have : IsIso v := isIso_of_reflects_iso _ F
  exact y.iso (asIso v)

include h


theorem Out.injective {X} (x : Out F X) (Y) :
    Function.Injective (F.map (X := X) (Y := Y)) := by
  have := h.additive
  intro v w e
  rw [← sub_eq_zero]
  have z : F.map (v-w) = 0 := by rw [F.map_sub,e,sub_self]
  obtain ⟨Z,a,t⟩ := C.fiber (v-w)
  obtain ⟨s,p⟩ := (h t).lift (k := 𝟙 _) (by rw [z,comp_zero])
  obtain ⟨s,rfl⟩ := x Z s
  have : IsIso (F.map (s ≫ a)) := by rw [F.map_comp,p]; infer_instance
  have : IsIso (s ≫ a) := isIso_of_reflects_iso _ F
  rw [← cancel_epi (s ≫ a), Category.assoc,t.comp,comp_zero,comp_zero]

theorem Out.mid {U X Y Z} {a : U ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Z}
    (t : C.tri a b) (k : C.tri b c)
    (u : Out F U) (x : Out F X) (z : Out F Z) : Out F Y := by
  have := h.additive
  intro W v
  obtain ⟨i,e⟩ := x W (F.map b ≫ v)
  have ai : a ≫ i = 0 := u.injective h W (by
    rw [F.map_comp,e,← Category.assoc,(h t).comp,zero_comp,F.map_zero])
  obtain ⟨j,rfl⟩ := t.desc ai
  obtain ⟨y,ey⟩ := (h k).desc (k := v - F.map j) (by
    rw [Preadditive.comp_sub,← F.map_comp,e,sub_self])
  obtain ⟨y,rfl⟩ := z _ y

  exact ⟨(c ≫ y) + j, by rw [F.map_add,F.map_comp,ey,sub_add_cancel]⟩

theorem RichImage.mid {U X Y Z : D} (t : D.ext X Y Z) (s : D.susp U Z)
    (x : RichImage F X) (z : RichImage F Z) (u : RichImage F U) :
    RichImage F Y := by
  obtain ⟨U',⟨a⟩,u⟩ := u
  obtain ⟨X',⟨b⟩,x⟩ := x
  obtain ⟨v,_,q⟩ := (t.rot' s).of_iso a.symm b.symm (.refl _)
  obtain ⟨v,rfl⟩ := u _ v
  obtain ⟨Y',w,r⟩ := C.cone v
  obtain ⟨Z',_,k⟩ := C.cone w
  have e : Nonempty (Z ≅ F.obj Z') :=
    (s.of_iso a.symm (.refl _)).iso ((r.susp k).map h)
  have zz : RichImage F (F.obj Z') := by
    obtain ⟨W,⟨i⟩,w⟩ := z
    exact ⟨W,⟨i ≪≫ e.some⟩,w⟩
  exact ⟨Y',((h r).cone_iso q).nonempty,Out.mid h r k u x zz.out⟩

theorem equivalence_rich (w : ∀ X, RichImage F X) : F.IsEquivalence where
  full := ⟨(w _).out _⟩
  faithful := ⟨fun e => (w _).out.injective h _ e⟩
  essSurj := ⟨fun X => (w X).imp (fun _ => And.left)⟩


open scoped ZeroObject

omit [F.ReflectsIsomorphisms] in
theorem RichImage.zero {X} (x : IsZero X) : RichImage F X := by
  have z := h.isZero (isZero_zero C)
  exact ⟨_,⟨z.iso x⟩,fun _ _ => ⟨0,z.eq_of_src _ _⟩⟩

end OAI.NumberTheory.Langlands.TriCat
