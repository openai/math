module

public import OAI.NumberTheory.Transcendence.MixedTate.BG.Ring
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Site
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Smooth affines

The category `Aff k` of smooth k-algebras and its Spec functor into
`SmFT k`. Constructors for basic Nis squares and affine Galois covers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.BG

open CategoryTheory AlgebraicGeometry

/-- A smooth k-algebra. We keep the ring map explicit to facilitate
passing between the two categories and use of the ring-hom API. -/
structure Aff (k : Type) [Field k] where
  R : Type
  [comm : CommRing R]
  base : k →+* R
  sm : base.Smooth

namespace Aff

attribute [instance] comm

variable {k : Type} [Field k] {A B C D : Aff k}

/-- Constructor, spelling out the underlying ring to help reduction. -/
@[implicit_reducible] def of (R : Type) [CommRing R] (b : k →+* R) (sm : b.Smooth) :
    Aff k := ⟨R, b, sm⟩

structure Hom (A B : Aff k) where
  hom : A.R →+* B.R
  over : hom.comp A.base = B.base

lemma Hom.inj : Function.Injective (hom : Hom A B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

instance : Category (Aff k) where
  Hom := Hom
  id _ := ⟨RingHom.id _, rfl⟩
  comp f g := ⟨g.hom.comp f.hom, by rw [RingHom.comp_assoc, f.over, g.over]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] lemma Hom.ext {f g : A ⟶ B} (e : f.hom = g.hom) : f = g := Hom.inj e

@[simp] lemma id_hom : (𝟙 A : A ⟶ A).hom = RingHom.id _ := rfl
@[simp] lemma comp_hom (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).hom = g.hom.comp f.hom := rfl

@[implicit_reducible] def ring (k : Type) [Field k] : Aff k ⥤ CommRingCat.{0} where
  obj A := .of A.R
  map f := CommRingCat.ofHom f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma ring_obj : (ring k).obj A = .of A.R := rfl
@[simp] lemma ring_map (f : A ⟶ B) : (ring k).map f = CommRingCat.ofHom f.hom := rfl

instance : (ring k).Faithful where
  map_injective h := Hom.ext (congrArg CommRingCat.Hom.hom h)

section

variable {R S : Type} [CommRing R] [CommRing S]

theorem et_smooth {f : R →+* S} (h : f.Etale) : f.Smooth :=
  ((RingHom.etale_iff_formallyUnramified_and_smooth f).mp h).2

theorem smooth_sp (f : R →+* S) : Smooth (Sp.map f) ↔ f.Smooth :=
  HasRingHomProperty.Spec_iff (P := @Smooth)

theorem etale_sp (f : R →+* S) : Etale (Sp.map f) ↔ f.Etale :=
  HasRingHomProperty.Spec_iff (P := @Etale)

theorem sp_injective : Function.Injective (Sp.map : (R →+* S) → _) :=
  Function.LeftInverse.injective Sp.pre_map

end

instance : Smooth (Sp.map A.base) := (smooth_sp _).mpr A.sm
instance : IsSFT (Sp.map A.base) where

@[implicit_reducible] def sp (A : Aff k) : SmFT k where
  X := Sp A.R
  π := Sp.map A.base

@[implicit_reducible] def Hom.sp (f : A ⟶ B) : B.sp ⟶ A.sp :=
  ⟨⟨Sp.map f.hom, (Sp.map_comp ..).symm.trans (congrArg Sp.map f.over)⟩⟩

@[simp] lemma sp_X : A.sp.X = Sp A.R := rfl
@[simp] lemma sp_π : A.sp.π = Sp.map A.base := rfl
@[simp] lemma Hom.sp_hom (f : A ⟶ B) : f.sp.base.hom = Sp.map f.hom := rfl

@[simp] lemma id_sp : (𝟙 A : A ⟶ A).sp = 𝟙 _ :=
  SmFT.Hom.ext (SFT.Hom.ext Sp.map_id)

@[simp] lemma comp_sp (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).sp = g.sp ≫ f.sp :=
  SmFT.Hom.ext (SFT.Hom.ext (Sp.map_comp ..))

@[implicit_reducible] def spec (k : Type) [Field k] : (Aff k)ᵒᵖ ⥤ SmFT k where
  obj A := A.unop.sp
  map f := f.unop.sp
  map_id _ := id_sp
  map_comp _ _ := comp_sp _ _

@[simp] lemma spec_obj (A : (Aff k)ᵒᵖ) : (spec k).obj A = A.unop.sp := rfl
@[simp] lemma spec_map {A B : (Aff k)ᵒᵖ} (f : A ⟶ B) : (spec k).map f = f.unop.sp := rfl

lemma sp_full (u : B.sp ⟶ A.sp) : ∃ f : A ⟶ B, f.sp = u := by
  refine ⟨⟨Sp.pre u.base.hom, sp_injective ?_⟩, SmFT.Hom.ext (SFT.Hom.ext (Sp.map_pre _))⟩
  rw [Sp.map_comp, Sp.map_pre]
  exact u.base.over

lemma sp_faithful : Function.Injective (Hom.sp : (A ⟶ B) → _) :=
  fun _ _ e => Hom.ext (sp_injective (congrArg (fun u : B.sp ⟶ A.sp => u.base.hom) e))

instance : (spec k).Full where
  map_surjective u := by
    obtain ⟨f, e⟩ := sp_full u
    exact ⟨f.op, e⟩

instance : (spec k).Faithful where
  map_injective := fun e => Quiver.Hom.unop_inj (sp_faithful e)

theorem affine_chart (X : SmFT k) {R : Type} [CommRing R] (e : Sp R ≅ X.X) :
    ∃ (b : k →+* R) (sm : b.Smooth) (i : (of R b sm).sp ≅ X), i.hom.base.hom = e.hom := by
  let b := Sp.pre (e.hom ≫ X.π)
  have hb : Sp.map b = e.hom ≫ X.π := Sp.map_pre _
  exact ⟨b, (smooth_sp _).mp (by rw [hb]; infer_instance), SmFT.isoMk (SFT.isoMk e hb.symm), rfl⟩

theorem of_affine (X : SmFT k) [IsAffine X.X] :
    ∃ A : Aff k, Nonempty (A.sp ≅ X) := by
  obtain ⟨_, _, e, _⟩ := affine_chart X X.X.isoSpec.symm
  exact ⟨_, ⟨e⟩⟩

section

variable {R : Type} [CommRing R]

/-- Étale extension. -/
@[implicit_reducible] def extEt (A : Aff k) (f : A.R →+* R) (h : f.Etale) : Aff k :=
  of R (f.comp A.base) (A.sm.comp (et_smooth h))

def toEt (f : A.R →+* R) (h : f.Etale) : A ⟶ A.extEt f h := ⟨f, rfl⟩

end

/-- Restrict to a basic open. -/
@[implicit_reducible] def loc (A : Aff k) (a : A.R) : Aff k :=
  A.extEt (toD a) (toD_et _)

def res (A : Aff k) (a : A.R) : A ⟶ A.loc a := toEt _ _

@[simp] lemma res_hom (a : A.R) : (A.res a).hom = toD a := rfl

theorem awayMap_comp {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    (Localization.awayMap f a).comp (toD a) = (toD (f a)).comp f :=
  RingHom.ext fun x => by
    rw [RingHom.comp_apply, RingHom.comp_apply, Localization.awayMap,
      IsLocalization.Away.map, toD, IsLocalization.map_eq]

def Hom.loc (f : A ⟶ B) (a : A.R) : A.loc a ⟶ B.loc (f.hom a) :=
  ⟨Localization.awayMap f.hom a, by
    change RingHom.comp _ ((toD a).comp _) = (toD _).comp _
    rw [← RingHom.comp_assoc, awayMap_comp, RingHom.comp_assoc, f.over]⟩

@[simp] lemma Hom.loc_hom (f : A ⟶ B) (a : A.R) :
    (f.loc a).hom = Localization.awayMap f.hom a := rfl

@[reassoc] lemma res_loc (f : A ⟶ B) (a : A.R) :
    A.res a ≫ f.loc a = f ≫ B.res (f.hom a) :=
  Hom.ext (awayMap_comp _ _)

instance (a : A.R) : Epi (A.res a) :=
  ⟨fun _ _ e => Hom.ext (viaD_ext (congrArg Hom.hom e))⟩

lemma res_univ (a : A.R) (f : A ⟶ B) (h : IsUnit (f.hom a)) :
    ∃ g, A.res a ≫ g = f := by
  obtain ⟨g, e⟩ := viaD h
  exact ⟨⟨g, by
    change g.comp ((toD a).comp _) = _
    rw [← RingHom.comp_assoc, e, f.over]⟩, Hom.ext e⟩

end Aff

/-- Basic affine Nisnevich square. -/
structure Patch (k : Type) [Field k] where
  A : Aff k
  B : Aff k
  a : A.R
  f : A ⟶ B
  nis : Nis a f.hom

namespace Patch

variable {k : Type} [Field k]

abbrev b (p : Patch k) := p.f.hom p.a
abbrev U (p : Patch k) := p.A.loc p.a
abbrev V (p : Patch k) := p.B.loc p.b
abbrev i (p : Patch k) : p.A ⟶ p.U := p.A.res p.a
abbrev j (p : Patch k) : p.B ⟶ p.V := p.B.res p.b
abbrev g (p : Patch k) : p.U ⟶ p.V := p.f.loc p.a

@[reassoc] theorem sq (p : Patch k) : p.i ≫ p.g = p.f ≫ p.j := Aff.res_loc _ _

@[reassoc] theorem sp_sq (p : Patch k) : p.g.sp ≫ p.i.sp = p.j.sp ≫ p.f.sp := by
  rw [← Aff.comp_sp, ← Aff.comp_sp, p.sq]

structure Hom (p q : Patch k) where
  A : p.A ⟶ q.A
  B : p.B ⟶ q.B
  U : p.U ⟶ q.U
  V : p.V ⟶ q.V
  f : A ≫ q.f = p.f ≫ B
  i : A ≫ q.i = p.i ≫ U
  j : B ≫ q.j = p.j ≫ V
  g : U ≫ q.g = p.g ≫ V

attribute [reassoc] Hom.f Hom.i Hom.j Hom.g

end Patch

/-- Finite affine Galois cover. -/
structure GalCover (k : Type) [Field k] where
  A : Aff k
  B : Aff k
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  f : A ⟶ B
  σ : I → (B ⟶ B)
  gal : Gal f.hom (fun i => (σ i).hom)

namespace GalCover

attribute [instance] fin ne

variable {k : Type} [Field k]

@[reassoc] theorem f_σ (p : GalCover k) (i : p.I) : p.f ≫ p.σ i = p.f :=
  Aff.Hom.ext (p.gal.base i)

@[reassoc] theorem σ_f_sp (p : GalCover k) (i : p.I) :
    (p.σ i).sp ≫ p.f.sp = p.f.sp := by rw [← Aff.comp_sp, p.f_σ]

theorem perm (p : GalCover k) (i : p.I) :
    ∃ e : Equiv.Perm p.I, ∀ j, p.σ j ≫ p.σ i = p.σ (e j) := by
  obtain ⟨e, h⟩ := p.gal.perm i
  exact ⟨e, fun j => Aff.Hom.ext (h j)⟩

end GalCover

/-! ## Affine conservativity criterion (assembly interface) -/

universe u

/-- A graded presheaf theory on smooth affines. -/
structure Theory (k : Type) [Field k] where
  H (n : ℤ) (A : Aff k) : Type u
  [zero (n : ℤ) (A : Aff k) : Zero (H n A)]
  map {n : ℤ} {A B : Aff k} (f : A ⟶ B) : H n A → H n B

attribute [instance] Theory.zero

/-- A theory satisfying

* zero on the empty scheme,
* injectivity on finite Galois covers,
* a weak form of MV on affine Nisnevich squares (with naturality),
* étale-local vanishing.
-/
structure Good {k : Type} [Field k] (F : Theory k) : Prop where
  id {n} {A : Aff k} (x : F.H n A) : F.map (𝟙 A) x = x
  comp {n} {A B C : Aff k} (f : A ⟶ B) (g : B ⟶ C) (x : F.H n A) :
    F.map (f ≫ g) x = F.map g (F.map f x)
  zero {A B : Aff k} (n : ℤ) (f : A ⟶ B) : F.map (n := n) f 0 = 0
  empty {n} (A : Aff k) [Subsingleton A.R] (x : F.H n A) : x = 0
  gal {n} (p : GalCover k) (x : F.H n p.A) : F.map p.f x = 0 → x = 0
  mv {n} (p : Patch k) (x : F.H n p.A) :
    F.map p.i x = 0 → F.map p.f x = 0 →
      ∃ (m : ℤ) (y : F.H m p.V), ∀ (q : Patch k) (h : p.Hom q),
        F.map h.V y = 0 → F.map h.A x = 0
  vanish {n} (A : Aff k) (x : F.H n A) (p : PrimeSpectrum A.R) :
    ∃ (B : Aff k) (f : A ⟶ B) (q : PrimeSpectrum B.R),
      f.hom.Etale ∧ F.map f x = 0 ∧ q.comap f.hom = p

/-- The affine conservativity theorem. -/
class Vanishing : Prop where
  kill {k : Type} [Field k] (F : Theory.{u} k) (g : Good F) {n} {A : Aff k} (x : F.H n A) :
    x = 0

end OAI.NumberTheory.Transcendence.MixedTate.BG
