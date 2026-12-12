module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Binders
public import OAI.NumberTheory.Transcendence.Eff.Tactic

/-! # Category rules for `eff`

Here we give the rules that don't need any libraries for effectiveness
other than the tactic itself. Think of them as rewrite rules: they translate
tasks into simpler (definitionally equal or nearly so) tasks.

* Isomorphisms represented by their forward morphism
* Functors by action on objects and morphisms
* Natural transformations by their components

These rules are for any categories with the requisite representation
instances, such as schemes but also cells.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open CategoryTheory

universe v u

/-! ## Isomorphisms -/

instance (priority := low) repIso {C : Type u} [Category.{v} C] (X Y : C) [ERep (X ⟶ Y)] :
    ERep (X ≅ Y) := .via Iso.hom

namespace CatEff

@[effect] lemma iso_hom :
    Can (ALL (C : Type u) [Category.{v} C] (X Y : C) [ERep (X ⟶ Y)],
      INPUT e : X ≅ Y, getE e.hom) := by
  eff_intro _ _ _ _ _ (e, h)
  eff_apply h

@[effect] lemma iso_mk :
    Can (ALL (C : Type u) [Category.{v} C] (X Y : C) [ERep (X ⟶ Y)],
      INPUT f, ALL g h h', getE (Iso.mk f g h h' : X ≅ Y)) := by
  eff_intro _ _ _ _ _ (f, h) _ _ _
  eff_apply h

@[effect] lemma iso_refl :
    Can (ALL (C : Type u) [Category.{v} C] (X : C) [ERep (X ⟶ X)],
      getE (𝟙 X) ⟶ₑ getE (Iso.refl X)) := by
  eff_intro _ _ _ _ h
  eff_apply h

@[effect] lemma iso_trans :
    Can (ALL (C : Type u) [Category.{v} C] (X Y Z : C) [ERep (X ⟶ Z)]
          (e : X ≅ Y) (d : Y ≅ Z),
      getE (e.hom ≫ d.hom) ⟶ₑ getE (e ≪≫ d)) := by
  eff_intro _ _ _ _ _ _ _ _ h
  eff_apply h

@[effect] lemma iso_symm :
    Can (ALL (C : Type u) [Category.{v} C] (X Y : C) [ERep (Y ⟶ X)] (e : X ≅ Y),
      getE e.inv ⟶ₑ getE e.symm) := by
  eff_intro _ _ _ _ _ _ h
  eff_apply h

@[effect] lemma iso_inv :
    Can (ALL (C : Type u) [Category.{v} C] (X Y : C) [ERep (Y ⟶ X)] (e : X ≅ Y),
      getE (CategoryTheory.inv e.hom) ⟶ₑ getE e.inv) := by
  eff_intro _ _ _ _ _ _ h
  rw [IsIso.Iso.inv_hom] at h
  eff_apply h

@[effect] lemma asIso :
    Can (ALL (C : Type u) [Category.{v} C] (X Y : C) [ERep (X ⟶ Y)],
      INPUT f : X ⟶ Y, ALL [IsIso f], getE (CategoryTheory.asIso f)) := by
  eff_intro _ _ _ _ _ (f, h) _
  eff_apply h

@[effect] lemma functor_mapIso :
    Can (ALL (C : Type u) [Category.{v} C] (D : Type*) [Category* D]
          (F : C ⥤ D) (X Y : C) [ERep (F.obj X ⟶ F.obj Y)] (e : X ≅ Y),
      getE (F.map e.hom) ⟶ₑ getE (F.mapIso e)) := by
  eff_intro _ _ _ _ _ _ _ _ _ h
  eff_apply h

/-! ## Small functors -/

local macro "ALLCAT " J:ident ", " t:term : term =>
  `(ALL ($J:ident : Type) [SmallCategory $J] [ERep $J] [∀ i j : $J, ERep (i ⟶ j)], $t)

@[effect] lemma obj :
    Can (ALLCAT J, ALLCAT K, INPUT F : J ⥤ K, getE F.obj) := by
  eff_intro _ _ _ _ _ _ _ _ (F, h)
  eff_rep at h
  eff

@[effect] lemma map :
    Can (ALLCAT J, ALLCAT K, INPUT F : J ⥤ K,
      INPUT (i j : J) (f : i ⟶ j), getE (F.map f)) := by
  eff_intro _ _ _ _ _ _ _ _ (F, h)
  eff_rep at h
  eff

@[effect] lemma functor_id :
    Can (ALLCAT J, getE (𝟭 J)) := by
  eff_intro _ _ _ _
  eff_split
  · eff_intro (i, h)
    eff_apply h
  · eff_intro i j (f, h)
    eff_apply h

@[effect] lemma functor_mk :
    Can (ALLCAT J, ALLCAT K, INPUT obj : J → K,
      INPUT mor : (x y : J) → (x ⟶ y) → (obj x ⟶ obj y),
      ALL h h', getE (CategoryTheory.Functor.mk obj (fun {x y} => mor x y) h h')) := by
  eff_intro _ _ _ _ _ _ _ _ (obj, ho) (mor, hm) h h'
  eff_split
  · eff_apply ho
  · eff_apply hm

@[effect] lemma functor_comp :
    Can (ALLCAT J, ALLCAT K, ALLCAT L, INPUT (F : J ⥤ K) (G : K ⥤ L),
      getE (F ⋙ G)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ _ F G
  eff_split
  · eff_intro i
    eff_change getE (G.obj (F.obj i))
    eff
  · eff_intro i j f
    eff_change getE (G.map (F.map f))
    eff

@[effect] lemma const_obj :
    Can (ALLCAT J, ALLCAT K, INPUT x : K,
      getE (𝟙 x) ⟶ₑ getE ((Functor.const J).obj x)) := by
  eff_intro _ _ _ _ _ _ _ _ (x, hx) h
  eff_split
  · eff_intro i
    eff_apply hx
  · eff_intro i j f
    eff_apply h

/-! ## Natural transformations -/

local macro "WITH_NT " J:ident C:ident F:ident G:ident ", " t:term : term =>
  `(ALL ($J:ident : Type) [SmallCategory $J] [ERep $J]
        ($C:ident : Type*) [Category* $C]
        ($F:ident $G:ident : $J ⥤ $C)
        [∀ i, ERep (Functor.obj $F i ⟶ Functor.obj $G i)], $t)

@[effect] lemma app :
    Can (WITH_NT J C F G,
      INPUT η : F ⟶ G, getE η.app) := by
  eff_intro _ _ _ _ _ _ _ _ (η, h)
  eff_apply h

@[effect] lemma iso_app :
    Can (WITH_NT J C F G, INPUT (e : F ≅ G) (i : J), getE (e.app i)) := by
  eff_intro _ _ _ _ _ _ _ _ e i
  eff_change getE (e.hom.app i)
  eff

@[effect] lemma nat_mk :
    Can (WITH_NT J C F G, INPUT app, ALL h, getE (NatTrans.mk app h : F ⟶ G)) := by
  eff_intro _ _ _ _ _ _ _ _ (app, ha) _
  eff_apply ha

@[effect] lemma nat_id :
    Can (ALL (J : Type) [SmallCategory J] [ERep J]
          (C : Type u) [Category.{v} C] (F : J ⥤ C)
          [∀ i, ERep (F.obj i ⟶ F.obj i)],
      (INPUT i, getE (𝟙 (F.obj i))) ⟶ₑ getE (𝟙 F)) := by
  eff_intro _ _ _ _ _ _ _ h
  eff_apply h

@[effect] lemma nat_comp :
    Can (WITH_NT J C F H, ALL (G : J ⥤ C) (f : F ⟶ G) (g : G ⟶ H),
      (INPUT i, getE (f.app i ≫ g.app i)) ⟶ₑ getE (f ≫ g)) := by
  eff_intro _ _ _ _ _ _ _ _ _ _ _ h
  eff_apply h

/-! ## Opposites, preorders -/

@[effect] lemma op :
    Can (ALL (ι : Type u) [ERep ι], INPUT x : ι, getE (Opposite.op x)) := by
  eff_intro _ _ (x, h)
  eff_apply h

@[effect] lemma unop :
    Can (ALL (ι : Type u) [ERep ι], INPUT x : ιᵒᵖ, getE (Opposite.unop x)) := by
  eff_intro _ _ (x, h)
  eff_apply h

@[effect] lemma hom_op :
    Can (ALL (J : Type) [SmallCategory J] (i j : J) [ERep (i ⟶ j)],
      INPUT f : i ⟶ j, getE f.op) := by
  eff_intro _ _ _ _ _ (f, h)
  eff_apply h

@[effect] lemma hom_unop :
    Can (ALL (J : Type) [SmallCategory J] (i j : Jᵒᵖ) [ERep (j.unop ⟶ i.unop)],
      INPUT f : i ⟶ j, getE f.unop) := by
  eff_intro _ _ _ _ _ (f, h)
  eff_apply h

@[effect] lemma preorder :
    Can (ALL (ι : Type) [Preorder ι] (i j : ι) (f : i ⟶ j), getE f) := by
  eff_intro _ _ _ _ _
  eff_change idleE
  eff

@[effect] lemma preorder_op :
    Can (ALL (ι : Type) [Preorder ι] (i j : ιᵒᵖ) (f : i ⟶ j), getE f) := by
  eff_intro _ _ _ _ _
  eff_change idleE
  eff

/-! ## Full subcategories -/

instance repFullSub {C : Type u} [Category.{v} C] [ERep C] (P : ObjectProperty C) :
    ERep P.FullSubcategory := .via ObjectProperty.FullSubcategory.obj

instance repFullHom {C : Type u} [Category.{v} C] (P : ObjectProperty C)
    (X Y : P.FullSubcategory) [ERep (X.obj ⟶ Y.obj)] :
    ERep (X ⟶ Y) := .via fun f => f.hom

@[effect] lemma full_obj :
    Can (ALL (C : Type u) [Category.{v} C] [ERep C] (P : ObjectProperty C),
      INPUT X : P.FullSubcategory, getE X.obj) := by
  eff_intro _ _ _ _ (X, h)
  eff_apply h

@[effect] lemma full_mk :
    Can (ALL (C : Type u) [Category.{v} C] [ERep C] (P : ObjectProperty C),
      INPUT X : C, ALL h, getE (⟨X,h⟩ : P.FullSubcategory)) := by
  eff_intro _ _ _ _ (X, h) _
  eff_apply h

@[effect] lemma full_hom :
    Can (ALL (C : Type u) [Category.{v} C] (P : ObjectProperty C)
          (X Y : P.FullSubcategory) [ERep (X.obj ⟶ Y.obj)],
      INPUT f : X ⟶ Y, getE f.hom) := by
  eff_intro _ _ _ _ _ _ (f, h)
  eff_apply h

@[effect] lemma full_homMk :
    Can (ALL (C : Type u) [Category.{v} C] (P : ObjectProperty C)
          (X Y : P.FullSubcategory) [ERep (X.obj ⟶ Y.obj)],
      INPUT f : X.obj ⟶ Y.obj, getE (P.homMk f : X ⟶ Y)) := by
  eff_intro _ _ _ _ _ _ (f, h)
  eff_apply h

@[effect] lemma full_ι :
    Can (ALLCAT J, ALL P : ObjectProperty J, getE P.ι) := by
  eff_intro _ _ _ _ _
  eff_split
  · eff_intro (X, h)
    eff_apply h
  · eff_intro _ _ (f, h)
    eff_apply h

end CatEff

end OAI.NumberTheory.Transcendence.Effective
