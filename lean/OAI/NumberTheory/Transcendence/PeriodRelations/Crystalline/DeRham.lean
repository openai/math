module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.WittVectors
public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.LogDerivative
public import OAI.NumberTheory.Transcendence.Geo.Log.Pairing
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.CrystallineExtension
public import OAI.NumberTheory.Transcendence.Geo.Log.CohSpec

/-!
# de Rham as a cohomology package

The groups are `Geo.N`, ordinary algebraic de Rham hypercohomology.
Also a log version on `Fam`.

`deRham k`, `deRham.c1 k`; `deRham.map` for pullback functoriality
over arbitrary base change.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open CategoryTheory AlgebraicGeometry Geo Opposite

variable {k l m : Type} [CommRing k] [CommRing l] [CommRing m]

abbrev forms (X : Fam k) := X.diff.cdga

abbrev formsScalar (X : Fam k) : (forms X).ConstMap k :=
  (X.spaceScalar (LogSch.spScalars k)).constMap

def spaceCup (A : DiffSpace) (s : A.Scalar k) : Cup k where
  cx := DiffSpace.derived.obj A
  scalar := DiffSpace.derived.scalar s
  one := A.one
  prod := DiffSpace.cup.obj A
  dga := DiffSpace.cup_dga _
  bilinear := DiffSpace.cup.bilinear s

lemma spaceCup_eq (A : DiffSpace) (s : A.Scalar k) :
    spaceCup A s = Cup.rg s.constMap := rfl

lemma spaceCup_maps {A B : DiffSpace} {s : A.Scalar k} {t : B.Scalar l}
    {σ : k →+* l} {f : B ⟶ A} (h : s.Maps t σ f) :
    (spaceCup A s).Maps (spaceCup B t) σ (DiffSpace.derived.map f) :=
  ⟨DiffSpace.derived.semi h, DiffSpace.map_one_obj f, DiffSpace.cup.naturality f⟩

lemma derivedMap_eq {A B : DiffSpace} (f : B ⟶ A) :
    DiffSpace.derived.map f = f.forms.cx.rg := rfl

/-- Total de Rham complex, also allowing logs. -/
def dr (X : Fam k) : Cup k := spaceCup X.space (X.spaceScalar (LogSch.spScalars k))

lemma dr_eq (X : Fam k) : dr X = Cup.rg (formsScalar X) := spaceCup_eq ..

section

variable {X : Fam k} {Y : Fam l} {Z : Fam m}
variable {σ : k →+* l} {τ : l →+* m}

def formsMap (f : Across σ Y X) : (forms X).Arrow (forms Y) :=
  f.allows.map.arrow

lemma maps_forms (f : Across σ Y X) :
    (formsScalar X).Maps (formsScalar Y) σ (formsMap f) :=
  (f.spaceScalar_maps σ (LogSch.unitsMap_mapSec σ)).constMap

def drMap (f : Across σ Y X) : (dr X).cx ⟶ₖ (dr Y).cx :=
  DiffSpace.derived.map f.space

lemma drMap_eq (f : Across σ Y X) :
    drMap f = (formsMap f).cx.rg := derivedMap_eq f.space

lemma maps_dr (f : Across σ Y X) : (dr X).Maps (dr Y) σ (drMap f) :=
  spaceCup_maps (f.spaceScalar_maps σ (LogSch.unitsMap_mapSec σ))

lemma formsMap_id {σ : k →+* k} (f : Across σ X X) (h : f.hom = 𝟙 _) :
    formsMap f = .id _ :=
  (congrArg DiffSpace.Hom.forms
    ((LogFam.Map.space_congr (f := f) (g := 𝟙 X) h).trans LogFam.Map.space_id)).trans
      DiffSpace.forms_id

lemma formsMap_comp (f : Across σ Y X) (g : Across τ Z Y)
    {υ : k →+* m} (e : Across υ Z X) (h : e.hom = g.hom ≫ f.hom) :
    formsMap e = (formsMap g).comp (formsMap f) :=
  (congrArg DiffSpace.Hom.forms
    ((LogFam.Map.space_congr (f := e) (g := f.comp g) h).trans (LogFam.Map.space_comp g f))).trans
      (DiffSpace.forms_comp _ _)

lemma drMap_id {σ : k →+* k} (f : Across σ X X) (h : f.hom = 𝟙 _) :
    drMap f = .id _ :=
  (congrArg DiffSpace.derived.map
    ((LogFam.Map.space_congr (f := f) (g := 𝟙 X) h).trans LogFam.Map.space_id)).trans
      DiffSpace.derived.map_id

lemma drMap_comp (f : Across σ Y X) (g : Across τ Z Y)
    {υ : k →+* m} (e : Across υ Z X) (h : e.hom = g.hom ≫ f.hom) :
    drMap e = (drMap g).comp (drMap f) :=
  (congrArg DiffSpace.derived.map
    ((LogFam.Map.space_congr (f := e) (g := f.comp g) h).trans (LogFam.Map.space_comp g f))).trans
      (DiffSpace.derived.map_comp _ _)

lemma dr_comm (X : Fam k) : (dr X).Comm := by
  intro i j n h x y
  have t : (dr X).prod.H h = (dr X).prod.flip.H h :=
    (Cup.rgFlip (forms X)).H_eq h
  rw [t, Cx.Pairing.flip_H_apply]

def drC1 (X : Fam k) (L : X.total.X.Line) : (dr X).cx.H 2 :=
  formsClass X.diff L

lemma drC1_iso {L M : X.total.X.Line} (h : L.Isomorphic M) :
    drC1 X L = drC1 X M := formsClass_iso X.diff h

lemma drC1_mul (X : Fam k) (L M : X.total.X.Line) :
    drC1 X (L*M) = drC1 X L + drC1 X M := formsClass_mul X.diff L M

lemma drMap_c1 (f : Across σ Y X) (L : X.total.X.Line) :
    (drMap f).H 2 (drC1 X L) = drC1 Y (f.hom.hom.lineMap L) :=
  formsClass_map X.diff Y.diff f.allows L

end

attribute [local irreducible] DiffSpace.derived DiffSpace.cup LogFam.space

def ordinaryCup (X : SchFT k) : Cup k where
  cx := (N k).obj (op X)
  one := (dr (ordinary X)).one
  prod := (Ncup k).app (op X)
  dga := (dr (ordinary X)).dga
  bilinear := Ncup_bilinear k _

lemma ordinaryCup_eq (X : SchFT k) : ordinaryCup X = dr (ordinary X) := rfl

lemma ordinaryCup_comm (X : SchFT k) : (ordinaryCup X).Comm :=
  dr_comm (ordinary X)

variable (k) in
def deRham : CycleClass.Coh k k where
  g X i := ((N k).obj (op X)).H i
  one X := (ordinaryCup X).hone
  cup X _ _ _ h := ((Ncup k).app (op X)).HLinear (Ncup_bilinear k (op X)) h
  one_cup X _ x := (ordinaryCup X).dga.H_one_mul x
  assoc X _ _ _ _ _ _ h g t x y z := (ordinaryCup X).dga.assoc.H h g t x y z
  comm X _ _ _ h x y := ordinaryCup_comm X h x y
  pull f i := Cx.Hom.HLinear ((N k).map f.op) (Cx.ScalarF.linear f.op) i

namespace deRham

variable (k) in
def c1 : (deRham k).C1 :=
  fun X L => drC1 (ordinary X) L

/-- Identity bridge when working with the explicit naïve de Rham model. -/
def toN (X : SchFT k) (i : ℤ) :
    (deRham k).g X i ≃ₗ[k] ((N k).obj (op X)).H i :=
  LinearEquiv.refl ..

lemma toN_one (X : SchFT k) :
    toN X 0 ((deRham k).one X) =
      ((N k).obj (op X)).cl ((Nunit X).f 0 (Cx.single.mk 0 1)) := by
  rw [Nunit, DiffSpace.Scalar.unit_one]
  rfl

lemma toN_cup (X : SchFT k) {i j n : ℤ} (h : i+j=n) (x y) :
    toN X n ((deRham k).cup X h x y) =
      ((Ncup k).app (op X)).H h (toN X i x) (toN X j y) := rfl

lemma toN_pull {X Y : SchFT k} (f : Y ⟶ X) (i : ℤ) (x) :
    toN Y i ((deRham k).pull f i x) =
      Cx.Hom.H ((N k).map f.op) i (toN X i x) := rfl

lemma toN_c1 (X : SchFT k) (L) :
    toN X 2 (c1 k X L) = drC1 (ordinary X) L := rfl

section

variable {X : SchFT k} {Y : SchFT l} {Z : SchFT m}
variable (σ : k →+* l) (f : Y.X ⟶ X.X) (w : f ≫ X.π = Y.π ≫ Sp.map σ)

/-- Pullback over a ring map. -/
def map (w : f ≫ X.π = Y.π ≫ Sp.map σ) (i : ℤ) :
    (deRham k).g X i →ₛₗ[σ] (deRham l).g Y i :=
  (drMap (.ordinary σ f w)).HSemilinear (maps_dr _).semi i

lemma map_one :
    map σ f w 0 ((deRham k).one X) = (deRham l).one Y :=
  (maps_dr (.ordinary σ f w)).hone

lemma map_cup {i j n : ℤ} (h : i+j=n) (x y) :
    map σ f w n ((deRham k).cup X h x y) =
      (deRham l).cup Y h (map σ f w i x) (map σ f w j y) :=
  (maps_dr (.ordinary σ f w)).prod.H h x y

lemma map_c1 (L) :
    map σ f w 2 (c1 k X L) = c1 l Y (f.lineMap L) :=
  drMap_c1 (.ordinary σ f w) L

lemma map_comp_eq (τ : l →+* m) (g : Z.X ⟶ Y.X) (w')
    {υ : k →+* m} (e : Z.X ⟶ X.X) (we) (h : e = g ≫ f)
    (i : ℤ) (x) :
    map τ g w' i (map σ f w i x) = map υ e we i x := by
  have t := drMap_comp (.ordinary σ f w) (.ordinary τ g w') (.ordinary υ e we)
    (LogSch.toUnits_ext h)
  have z := (Cx.Hom.congr_H t x).symm
  rw [Cx.Hom.comp_H] at z
  exact z

lemma map_comp (τ : l →+* m) (g : Z.X ⟶ Y.X) (w') (i : ℤ) (x) :
    map τ g w' i (map σ f w i x) = map (τ.comp σ) (g ≫ f) (w_comp w w') i x :=
  map_comp_eq σ f w τ g w' _ _ rfl i x

lemma map_id (i : ℤ) (x) :
    map (.id k) (𝟙 X.X) (w_id (𝟙 X)) i x = x :=
  (Cx.Hom.congr_H (drMap_id (.ordinary _ _ (w_id (𝟙 X))) (LogSch.toUnits_ext rfl)) x).trans
    (by rw [Cx.Hom.id_H]; rfl)

end

lemma pull_eq_map {X Y : SchFT k} (f : Y ⟶ X) (i : ℤ) (x) :
    (deRham k).pull f i x = map (.id k) f.hom (w_id f) i x :=
  Cx.Hom.congr_H
    (congrArg DiffSpace.derived.map
      (LogFam.Map.space_congr (f := (LogFam.ofSFT _).map f)
        (g := Across.ordinary _ _ (w_id f)) (LogSch.toUnits_ext rfl))) x

lemma toN_map_cart (σ : k →+* l) (X : SchFT k) (i : ℤ) (x) :
    toN _ i (map σ _ (X.cart (Sp.map σ)).pb.w i x) =
      ((Nbase σ).app (op X)).H i (toN X i x) :=
  Cx.Hom.congr_H
    (congrArg DiffSpace.derived.map
      (LogFam.Map.space_congr (f := Across.ordinary _ _ (X.cart (Sp.map σ)).pb.w)
        (g := (naiveCart σ).app X) (LogSch.toUnits_ext rfl))) x

variable (k) (good : SchFT k → Prop)

lemma law : (deRham k).Law good where
  pull_id _ _ := by ext; rw [pull_eq_map]; exact map_id _ _
  pull_comp _ _ _ f g i := by
    ext x
    rw [LinearMap.comp_apply, pull_eq_map, pull_eq_map, pull_eq_map]
    exact (map_comp_eq _ _ _ _ _ _ _ _ rfl i x).symm
  pull_one _ _ f := by rw [pull_eq_map, map_one]
  pull_cup _ _ f _ _ _ h x y := by rw [pull_eq_map, map_cup, pull_eq_map, pull_eq_map]

lemma c1Law : (deRham k).C1Law (c1 k) good where
  iso {X} _ _ _ h := drC1_iso (X := ordinary X) h
  mul {X} _ := drC1_mul (ordinary X)
  pull _ _ f L := by rw [pull_eq_map, map_c1]

end deRham

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open CategoryTheory AlgebraicGeometry

class DRFacts : Prop where
  pbf (k : Type) [CommRing k] :
    (deRham k).BundleFormula (deRham.c1 k) (fun X => Smooth X.π)

namespace dr

variable {k l : Type} [CommRing k] [CommRing l] [LogFam.CohFacts]

attribute [local irreducible] DiffSpace.derived

lemma hbc {σ : k →+* l} {X : Fam k} {Y : Fam l}
    {f : Across σ Y X} (adm : X.Admissible) (ft : IsSFT X.π.hom) (bc : f.IsBC)
    (h : σ.Flat ∨ (X.FlatFamily ∧ ∀ i, Module.Flat k ((dr X).cx.H i))) :
    (drMap f).HBC σ := by
  have t := @LogFam.CohFacts.vertex_hbc _ _ _ _ _ σ _ _
    (𝟙 (Sp k)) (inferInstanceAs (IsIso (𝟙 (Sp k))))
    (𝟙 (Sp l)) (inferInstanceAs (IsIso (𝟙 (Sp l)))) _ _ _ f adm ft bc
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact t h

end dr

namespace deRham

variable {k l : Type} [CommRing k] [CommRing l] [LogFam.CohFacts]

attribute [local irreducible] DiffSpace.derived

lemma bc {σ : k →+* l} {X : SchFT k} {Y : SchFT l} {f : Y.X ⟶ X.X}
    (h : σ.Flat) (sq : IsPullback f Y.π X.π (Sp.map σ)) (i : ℤ) :
    IsBC σ (map σ f sq.w i) := by
  have t := dr.hbc (f := .ordinary σ f sq.w) (LogFam.admissible_ofSFT _ X)
    (inferInstanceAs (IsSFT X.π))
    ⟨LogSch.unitsMap_strict f, LogSch.unitsMap_strict _, sq⟩ (Or.inl h)
  exact t.isBC i

lemma finite [IsNoetherianRing k] (X : SchFT k) (hp : IsProjective X.π) (i : ℤ) :
    Module.Finite k ((deRham k).g X i) :=
  Geo.N_finite X hp i

end deRham

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
