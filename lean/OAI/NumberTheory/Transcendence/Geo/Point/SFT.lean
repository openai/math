module

public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Separated schemes of finite type over S

A category wrapper over `S : Scheme`, with lightweight projections.
-/
@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u
variable {X S T Y Z : Scheme.{u}}
variable {R : Type u} [CommRing R]

/-- Separated and of finite type. -/
@[mk_iff] class IsSFT (f : X ⟶ S) : Prop extends
  IsSeparated f, QuasiCompact f, LocallyOfFiniteType f

lemma isSFT_eq : @IsSFT =
    (@IsSeparated ⊓ (@QuasiCompact ⊓ @LocallyOfFiniteType) :
      MorphismProperty Scheme) := by
  ext X Y f
  exact isSFT_iff f

set_option backward.isDefEq.respectTransparency.types false in
instance : MorphismProperty.IsMultiplicative @IsSFT := by
  rw [isSFT_eq]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
instance : MorphismProperty.IsStableUnderBaseChange @IsSFT := by
  rw [isSFT_eq]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
instance : IsZariskiLocalAtTarget @IsSFT := by
  rw [isSFT_eq]
  infer_instance

instance : IsSFT (𝟙 S) where

set_option backward.isDefEq.respectTransparency.types false in
instance (f : X ⟶ Y) (g : Y ⟶ Z) [IsSFT f] [IsSFT g] : IsSFT (f ≫ g) :=
  MorphismProperty.comp_mem _ f g inferInstance inferInstance

set_option backward.isDefEq.respectTransparency.types false in
instance (f : X ⟶ S) (g : Y ⟶ S) [IsSFT f] : IsSFT (pullback.snd f g) :=
  MorphismProperty.pullback_snd (P := @IsSFT) f g inferInstance

set_option backward.isDefEq.respectTransparency.types false in
instance (f : X ⟶ S) (g : Y ⟶ S) [IsSFT g] : IsSFT (pullback.fst f g) :=
  MorphismProperty.pullback_fst (P := @IsSFT) f g inferInstance

lemma IsSFT.of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsSFT (f ≫ g)]
    [QuasiSeparated g] : IsSFT f where
  toIsSeparated := IsSeparated.of_comp f g
  toQuasiCompact := QuasiCompact.of_comp f g
  toLocallyOfFiniteType := locallyOfFiniteType_of_comp f g


/-- Point over a base point. -/
abbrev Scheme.Hom.fiberPt (π : X ⟶ S) (s : S.pt R) :=
  {x : X.pt R // π.pt x = s}

/-- Separated schemes of finite type over S. -/
structure SFT (S : Scheme.{u}) where
  X : Scheme.{u}
  π : X ⟶ S
  [sft : IsSFT π]

abbrev SchFT (R : Type u) [CommRing R] := SFT (Sp R)

namespace SFT

attribute [instance] sft

/-- Point of an SFT scheme over a base point. -/
abbrev pt (A : SFT S) (s : S.pt R) := A.π.fiberPt s

structure Hom (A B : SFT S) where
  hom : A.X ⟶ B.X
  over : hom ≫ B.π = A.π

variable {A B C : SFT S}

lemma Hom.ext' (f g : Hom A B) (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category (SFT S) where
  Hom := Hom
  id A := ⟨𝟙 A.X, Category.id_comp _⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc,g.over,f.over]⟩
  id_comp f := Hom.ext' _ _ (Category.id_comp _)
  comp_id f := Hom.ext' _ _ (Category.comp_id _)
  assoc f g h := Hom.ext' _ _ (Category.assoc _ _ _)

@[ext] lemma Hom.ext {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext' f g h

@[simp] lemma id_hom : (𝟙 A : A ⟶ A).hom = 𝟙 A.X := rfl
@[simp] lemma comp_hom (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

attribute [reassoc (attr := simp)] Hom.over

instance (f : A ⟶ B) : IsSFT f.hom :=
  have : IsSFT (f.hom ≫ B.π) := f.over.symm ▸ A.sft
  IsSFT.of_comp _ B.π

variable {s : S.pt R}

@[simp] lemma Hom.pt_over (f : A ⟶ B) (x : A.X.pt R) :
    B.π.pt (f.hom.pt x) = A.π.pt x := by
  rw [← Scheme.pt.pt_comp, f.over]

def Hom.pt (f : A ⟶ B) (x : A.pt s) : B.pt s :=
  ⟨f.hom.pt x.val, by rw [f.pt_over]; exact x.property⟩

@[simp] lemma pt_id (x : A.pt s) : (𝟙 A : A ⟶ A).pt x = x :=
  Subtype.ext (Scheme.pt.pt_id _)

@[simp] lemma pt_comp (f : A ⟶ B) (g : B ⟶ C) (x : A.pt s) :
    (f ≫ g).pt x = g.pt (f.pt x) :=
  Subtype.ext (Scheme.pt.pt_comp _ _ _)

lemma pt_val (f : A ⟶ B) (x : A.pt s) : (f.pt x).val = f.hom.pt x.val := rfl

@[simps] def forget (S : Scheme.{u}) : SFT S ⥤ Scheme where
  obj := SFT.X
  map := Hom.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget S).Faithful := ⟨fun e => Hom.ext e⟩

instance (f : A ⟶ B) [IsIso f] : IsIso f.hom :=
  inferInstanceAs (IsIso ((forget S).map f))

theorem isIso_of_hom (f : A ⟶ B) [IsIso f.hom] : IsIso f :=
  ⟨⟨⟨inv f.hom, by rw [← f.over, IsIso.inv_hom_id_assoc]⟩,
    Hom.ext (IsIso.hom_inv_id _), Hom.ext (IsIso.inv_hom_id _)⟩⟩

instance : (forget S).ReflectsIsomorphisms :=
  ⟨fun f h => @isIso_of_hom _ _ _ f h⟩

@[simp] lemma inv_hom (f : A ⟶ B) [IsIso f] : (inv f).hom = inv f.hom :=
  (forget S).map_inv f

@[simps] def isoMk (e : A.X ≅ B.X) (he : e.hom ≫ B.π = A.π) : A ≅ B where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, by rw [← he, e.inv_hom_id_assoc]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id


@[reassoc (attr := simp)] lemma hom_inv_hom (e : A ≅ B) :
    e.hom.hom ≫ e.inv.hom = 𝟙 _ := by rw [← comp_hom, e.hom_inv_id, id_hom]

@[reassoc (attr := simp)] lemma inv_hom_hom (e : A ≅ B) :
    e.inv.hom ≫ e.hom.hom = 𝟙 _ := by rw [← comp_hom, e.inv_hom_id, id_hom]

@[simp] lemma hom_inv_pt (e : A ≅ B) (x : A.pt s) :
    e.inv.pt (e.hom.pt x) = x := by rw [← pt_comp, e.hom_inv_id, pt_id]

@[simp] lemma inv_hom_pt (e : A ≅ B) (x : B.pt s) :
    e.hom.pt (e.inv.pt x) = x := by rw [← pt_comp, e.inv_hom_id, pt_id]

end SFT

end AlgebraicGeometry
