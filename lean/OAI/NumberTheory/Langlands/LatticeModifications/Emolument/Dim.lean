module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Relief

/-!
# Dark arrow bookkeeping

Nullity calculus for the intrinsic packet test.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open _root_.CategoryTheory Limits DG Test

namespace Trim

variable {A B : Type*} [Category* A] [Category* B] {x y z t v w : A}
    {f : x ⟶ y} {g : z ⟶ t} {h : v ⟶ w}

theorem refl (f : x ⟶ y) : Trim f f :=
  ⟨rfl,Iso.refl _,(Category.comp_id _).trans (Category.id_comp _).symm⟩

theorem aligned (e : Aligned f g) : Trim f g := by
  cases e; exact refl _

theorem start (e : z = x) (f : x ⟶ y) : Trim (eqToHom e ≫ f) f :=
  ⟨e,Iso.refl _,Category.comp_id _⟩

theorem trans (a : Trim f g) (b : Trim g h) : Trim f h := by
  obtain ⟨rfl,i,c⟩ := a
  obtain ⟨rfl,j,d⟩ := b
  refine ⟨rfl,i ≪≫ j,?_⟩
  rw [Iso.trans_hom, ← Category.assoc, c, Category.assoc, d]
  simp

theorem symm (a : Trim f g) : Trim g f := by
  obtain ⟨rfl,i,c⟩ := a
  simp only [eqToHom_refl, Category.id_comp] at c
  exact ⟨rfl,i.symm,by simp [← c]⟩

theorem nil [HasZeroMorphisms A] (a : Trim f g) :
    f = 0 ↔ g = 0 := by
  obtain ⟨e,i,c⟩ := a
  rw [← comp_eq_zero_iff_of_epi (eqToHom e), ← c, ← zero_comp (f := i.hom), cancel_mono]

theorem map (a : Trim f g) (F : A ⥤ B) : Trim (F.map f) (F.map g) := by
  obtain ⟨rfl,i,c⟩ := a
  simp only [eqToHom_refl, Category.id_comp] at c
  exact ⟨rfl,F.mapIso i,by rw [Functor.mapIso_hom, ← F.map_comp, c]; simp⟩

theorem map_iff (F : A ⥤ B) [F.Full] [F.Faithful] {g : x ⟶ t} :
    Trim (F.map f) (F.map g) ↔ Trim f g := by
  refine ⟨?_,(·.map F)⟩
  rintro ⟨_,i,c⟩
  simp only [eqToHom_refl, Category.id_comp] at c
  refine ⟨rfl,F.preimageIso i, F.map_injective ?_⟩
  simpa using c

end Trim

set_option backward.isDefEq.lazyProjDelta false

section

variable {K : Shape} {C D : DGCat.{0}}

theorem post_nil (F : Enh D C) {x y : Diag K D} :
    postMap F (0 : x ⟶ y) = 0 :=
  (F.post K).h.map_zero _ _

theorem Trim.post (F : Enh D C) {x y z t : Diag K D} {f : x ⟶ y} {g : z ⟶ t}
    (a : Trim f g) : Trim (postMap F f) (postMap F g) :=
  a.map (F.post K).h

variable (x : Diag K D) {F G H I : Enh D C} {f : F ⟶ G}

theorem Trim.pre {g : I ⟶ H} (a : Trim f g) :
    Trim (preMap x f) (preMap x g) :=
  a.map (x.pre C).h

variable [(x.pre C).h.Faithful]

theorem Trim.pre_iff [(x.pre C).h.Full] {g : F ⟶ H} :
    Trim (preMap x f) (preMap x g) ↔ Trim f g :=
  Trim.map_iff _

private theorem detect_pre : preMap x f = 0 ↔ f = 0 := by
  change (x.pre C).h.map f = 0 ↔ _
  rw [← (x.pre C).h.map_zero]
  exact ⟨fun e => (x.pre C).h.map_injective e, fun e => congrArg _ e⟩

end

variable {ι : Type} {S : Test ι} [PushLaw] (m : S.Push)
  {C : DGCat.{0}}

theorem trim_core (X : (S.Rep C).Obj) :
    Trim ((m.mark C).arrow X) (postMap X m.core.s) := by
  rw [m.arrow_mark C X]
  exact .start _ _

theorem expressed_mark (X : (S.Rep C).Obj) :
    Expressed m ((m.mark C).arrow X) := by
  obtain ⟨i,β,b,h⟩ := PushLaw.core m
  refine ⟨β,b,?_⟩
  have k : Trim (preMap S.embed m.core.s) (postMap S.embed β) :=
    ⟨_,i,h⟩
  exact ((trim_core m X).pre _).trans <|
    (Trim.aligned (preMap_postMap ..)).trans <|
      (k.post X).trans (Trim.aligned (postMap_postMap ..).symm)

variable (hu : ∃! β, Expression m β) [(S.embed.pre C).h.Faithful]
include hu

theorem expressed [(S.embed.pre C).h.Full]
    {X Y : (S.Rep C).Obj} (f : X ⟶ Y) :
    Expressed m f ↔ Trim f ((m.mark C).arrow X) := by
  obtain ⟨β,b,h⟩ := expressed_mark m X
  refine ⟨?_,fun e => ⟨_,b,(e.pre _).trans h⟩⟩
  rintro ⟨β',b',z⟩
  rw [hu.unique b' b] at z
  exact (Trim.pre_iff _).mp (z.trans h.symm)

theorem dim (X : (S.Rep C).Obj) :
    Dark m X ↔ (m.mark C).arrow X = 0 := by
  obtain ⟨β,b,h⟩ := expressed_mark m X
  rw [← detect_pre S.embed, h.nil]
  refine ⟨?_,fun u => ⟨_,b,u⟩⟩
  rintro ⟨β',b',z⟩
  rwa [hu.unique b b']

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
