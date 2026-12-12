module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT

/-! # Category of good pairs -/
@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

/-- Smooth projective scheme over `S` equipped with a good boundary and a chosen
open complement. The labels are ordered for writing residue isomorphisms;
morphisms need not respect labels. -/
structure SnPair (S : Scheme.{0}) where
  bar : SFT S
  Label : Type
  [labelOrder : LinearOrder Label]
  D : Label → bar.X.IdealSheafData
  snc : bar.π.SNC D
  [projective : IsProjective bar.π]
  U : SFT S
  j : U ⟶ bar
  [openImm : IsOpenImmersion j.hom]
  range : ∀ x, x ∈ Set.range j.hom ↔ ∀ i, x ∉ (D i).support

/-- Good pairs over a ring. -/
abbrev SNC (K : Type) [CommRing K] := SnPair (Sp K)

namespace SnPair

attribute [instance] labelOrder projective openImm

variable {S : Scheme.{0}} {X Y Z : SnPair S}

instance (X : SnPair S) : IsProper X.bar.π := IsProjective.isProper _
instance (X : SnPair S) : Smooth X.bar.π := X.snc.smooth
instance (X : SnPair S) : Smooth X.U.π := by rw [← X.j.over]; infer_instance
instance (X : SnPair S) : Finite X.Label := X.snc.finite

structure Hom (X Y : SnPair S) where
  bar : X.bar ⟶ Y.bar
  U : X.U ⟶ Y.U
  comm : U ≫ Y.j = X.j ≫ bar

theorem Hom.comm_hom (f : Hom X Y) :
    f.U.hom ≫ Y.j.hom = X.j.hom ≫ f.bar.hom :=
  congrArg SFT.Hom.hom f.comm

attribute [reassoc] Hom.comm Hom.comm_hom

theorem Hom.ext_aux {f g : Hom X Y} (h : f.bar = g.bar) : f = g := by
  have u : f.U = g.U := SFT.Hom.ext (by
    rw [← cancel_mono Y.j.hom, f.comm_hom, g.comm_hom, h])
  cases f; cases g; cases h; cases u; rfl

instance : Category (SnPair S) where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.bar ≫ g.bar, f.U ≫ g.U, by simp [Hom.comm, Hom.comm_assoc]⟩
  id_comp f := Hom.ext_aux (Category.id_comp _)
  comp_id f := Hom.ext_aux (Category.comp_id _)
  assoc f g h := Hom.ext_aux (Category.assoc _ _ _)

@[ext] theorem Hom.ext {f g : X ⟶ Y} (h : f.bar = g.bar) : f = g := Hom.ext_aux h

@[simp] theorem id_bar : (𝟙 X : X ⟶ X).bar = 𝟙 _ := rfl
@[simp] theorem id_U : (𝟙 X : X ⟶ X).U = 𝟙 _ := rfl
@[simp] theorem comp_bar (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).bar = f.bar ≫ g.bar := rfl
@[simp] theorem comp_U (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).U = f.U ≫ g.U := rfl

@[simps]
def barF (S : Scheme.{0}) : SnPair S ⥤ SFT S where
  obj := bar
  map := Hom.bar

@[simps]
def openF (S : Scheme.{0}) : SnPair S ⥤ SFT S where
  obj := U
  map := Hom.U

instance : (barF S).Faithful := ⟨fun e => Hom.ext e⟩

instance (f : X ⟶ Y) [IsIso f] : IsIso f.bar :=
  inferInstanceAs (IsIso ((barF S).map f))
instance (f : X ⟶ Y) [IsIso f] : IsIso f.U :=
  inferInstanceAs (IsIso ((openF S).map f))

@[simp] theorem inv_bar (f : X ⟶ Y) [IsIso f] : (inv f).bar = inv f.bar := (barF S).map_inv f
@[simp] theorem inv_U (f : X ⟶ Y) [IsIso f] : (inv f).U = inv f.U := (openF S).map_inv f

theorem isIso_mk (f : X ⟶ Y) [IsIso f.bar] [IsIso f.U] : IsIso f :=
  ⟨⟨⟨inv f.bar, inv f.U, by
      rw [← cancel_mono f.bar, Category.assoc, Category.assoc, ← f.comm]; simp⟩,
    Hom.ext (IsIso.hom_inv_id f.bar), Hom.ext (IsIso.inv_hom_id f.bar)⟩⟩

end SnPair
end OAI.NumberTheory.Transcendence
