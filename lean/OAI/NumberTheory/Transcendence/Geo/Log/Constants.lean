module

public import OAI.NumberTheory.Transcendence.Geo.Log.Comparison
public import OAI.NumberTheory.Transcendence.Geo.Betti.Zigzag

/-!
# From constants to de Rham cochains

Includes `Geo.toHol`, from constant-sheaf hypercohomology to holomorphic forms.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

private lemma coeffSection_nat {S : Site} {T : Site} (f : Geom S T)
    {K : Cx} {L : Cx} (m : K ⟶ₖ L) :
    (CxSh.Arrow.const f m).global.comp (Betti.coeffSection T K) =
      (Betti.coeffSection S L).comp m := rfl

private lemma coeffSection_linear (R : Type*) [Ring R] (S : Site) (K : Cx) [K.Scalar R] :
    (Betti.coeffSection S K).Linear R := fun _ _ _ => rfl

variable {R L : Type} [CommRing R] [CommRing L]

namespace DiffSpace

variable {A B : DiffSpace} {f : A ⟶ B} {σ : R →+* L}
variable {s : B.Scalar R} {t : A.Scalar L}

namespace Scalar

abbrev source (A : DiffSpace) (R : Type) [CommRing R] :=
  (CxSh.const A.site (Cx.single 0 R)).Rsections

attribute [local irreducible] CxSh.sectionCx CxSh.god
  CxSh.Hom.rg CxSh.Arrow.rg CxSh.Hom.onSection CxSh.Arrow.onSection

/-- From constant-sheaf cochains. -/
def augment (s : A.Scalar R) : source A R ⟶ₖ derived.obj A :=
  s.constMap.single.rg

lemma augment_linear (s : A.Scalar R) :
    letI := derived.scalar s
    s.augment.Linear R := by
  let := s.constMap.scalar
  exact s.constMap.single_linear.rg

lemma Maps.augment (h : s.Maps t σ f) :
    (derived.map f).comp s.augment =
      t.augment.comp
        (CxSh.Arrow.const f.arrow.base (Cx.single.map 0 σ.toAddMonoidHom)).rg := by
  change f.forms.cx.rg.comp s.constMap.single.rg = t.constMap.single.rg.comp _
  rw [← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow,
    ← CxSh.Arrow.rg_comp, h.constMap.single, CxSh.Arrow.rg_comp]
  rfl

/-- Constant global forms. -/
def singleSection (s : A.Scalar R) : Cx.single 0 R ⟶ₖ sections.obj A :=
  s.constMap.single.arrow.global.comp (Betti.coeffSection _ _)

lemma singleSection_linear (s : A.Scalar R) :
    letI := sections.scalar s
    s.singleSection.Linear R := by
  let := s.constMap.scalar
  exact (show s.constMap.single.arrow.global.Linear R from
    s.constMap.single_linear.arrow.onSection _).comp (coeffSection_linear _ _ _)

lemma Maps.singleSection (h : s.Maps t σ f) :
    (sections.map f).comp s.singleSection =
      t.singleSection.comp (Cx.single.map 0 σ.toAddMonoidHom) := by
  change f.forms.cx.global.comp _ = _
  rw [Scalar.singleSection, ← Cx.Hom.comp_assoc, ← CxSh.Arrow.global_comp,
    h.constMap.single, CxSh.Arrow.global_comp, Cx.Hom.comp_assoc, coeffSection_nat]
  rfl

/-- Constant cochains in degree zero. -/
def unit (s : A.Scalar R) : Cx.single 0 R ⟶ₖ derived.obj A :=
  (into.obj A).comp s.singleSection

lemma unit_eq (s : A.Scalar R) :
    s.unit = s.augment.comp (Betti.coeffUnit _ _) := by
  change A.cdga.cx.intoRsections.comp _ = _
  rw [singleSection, ← Cx.Hom.comp_assoc, CxSh.Arrow.intoRsections, CxSh.Hom.rg_arrow]
  rfl

attribute [local irreducible] derived sections into singleSection

lemma unit_linear (s : A.Scalar R) :
    letI := derived.scalar s
    s.unit.Linear R := by
  let := derived.scalar s
  let := sections.scalar s
  exact (into.linear s).comp (singleSection_linear s)

lemma Maps.unit (h : s.Maps t σ f) :
    (derived.map f).comp s.unit = t.unit.comp (Cx.single.map 0 σ.toAddMonoidHom) := by
  unfold Scalar.unit TheoryMap.obj
  rw [← Cx.Hom.comp_assoc, into.naturality, Cx.Hom.comp_assoc, h.singleSection]
  rfl

end Scalar

variable {J I : Type*} [Category* J] [Category* I]
variable {X Y : J ⥤ DiffSpace}

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

namespace Scalars

abbrev source (X : J ⥤ DiffSpace) (R : Type) [CommRing R] :=
  (Coeffs.const (sites X) (Cx.single 0 R)).Rsections

def augment (s : Scalars X R) : Cx.NatX (source X R) (derived.eval X) where
  app i := (s.app i.unop).augment
  naturality f := (s.natural f.unop).augment

lemma augment_eq (s : Scalars X R) :
    s.augment = s.over.constMap.single.rg := rfl

attribute [local irreducible] derived sections into Scalar.augment Scalar.singleSection Scalar.unit

lemma augment_app (s : Scalars X R) (i) :
    s.augment.app i = (s.app i.unop).augment := rfl

lemma augment_linear (s : Scalars X R) :
    letI := derived.scalars s
    s.augment.Linear R :=
  fun i => Scalar.augment_linear (s.app i.unop)

lemma Maps.augment {s : Scalars Y R} {t : Scalars X L} {η : X ⟶ Y}
    (h : s.Maps t σ η) :
    (derived.nat η).comp s.augment =
      t.augment.comp (Coeffs.Arrow.const (plsArrow η).base
        (Cx.single.map 0 σ.toAddMonoidHom)).rg :=
  Cx.NatX.ext fun i => (h i.unop).augment

lemma augment_reindex (s : Scalars X R) (G : I ⥤ J) :
    (s.reindex G).augment = s.augment.whisker G.op := rfl

lemma unit_naturality (s : Scalars X R) {i j : J} (f : i ⟶ j) :
    ((derived.eval X).map f.op).comp (s.app j).unit = (s.app i).unit :=
  (s.natural f).unit

lemma singleSection_naturality (s : Scalars X R) {i j : J} (f : i ⟶ j) :
    ((sections.eval X).map f.op).comp (s.app j).singleSection = (s.app i).singleSection :=
  (s.natural f).singleSection

end Scalars
end DiffSpace

open DiffSpace

attribute [local instance] Cx.ScalarF.comp'

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  derived sections into
  Scalar.augment Scalar.singleSection Scalar.unit

namespace Analytic.PlotCat

def holAugment :
    Cx.NatX ((forgetTop _).op ⋙ Betti.sheafTheory ℂ) holDR :=
  holScalars.augment

lemma holAugment_linear : holAugment.Linear ℂ :=
  holScalars.augment_linear

end Analytic.PlotCat

open Analytic

attribute [local irreducible]
  LogFam.space LogFam.Map.space LogFam.spaceScalar Geo.compareMap

namespace Geo

variable {K : Type} [CommRing K] (σ : K →+* ℂ)

/-- From constant-sheaf cohomology on analytifications. -/
def toHol :
    Cx.NatX ((SFT.anFunctor (Sp.pt σ)).op ⋙ Betti.sheafTheory ℂ) (Hol σ) :=
  PlotCat.holAugment.whisker (SFT.anPlotFunctor (Sp.pt σ)).op

lemma toHol_linear : (toHol σ).Linear ℂ :=
  fun _ => PlotCat.holAugment_linear _

lemma toHol_eq : toHol σ = (holScalars σ).augment := rfl

attribute [local implicit_reducible] SFT.baseChangeFunctor
section

attribute [local irreducible]
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar PlotCat.holAugment

lemma toHol_base (τ : L →+* ℂ) (f : K →+* L) (h : τ.comp f = σ)
    (X : SchFT K) :
    ((HolBase σ τ f h).app (op X)).comp ((toHol σ).app (op X)) =
      ((toHol τ).app (op (X.baseChange (Sp.map f)))).comp
        ((Betti.sheafTheory ℂ).map ((SFT.anBC _ (hol_pt_comp h)).app X).op) :=
  PlotCat.holAugment.naturality ((SFT.anPlotBC _ (hol_pt_comp h)).app X).op

end

/-- Constant algebraic de Rham cochains. -/
def Nunit (X : SchFT K) : Cx.single 0 K ⟶ₖ (N K).obj (op X) :=
  ((naiveScalars K).app X).unit

lemma Nunit_linear (X : SchFT K) : (Nunit X).Linear K :=
  Scalar.unit_linear ((naiveScalars K).app X)

lemma Nunit_naturality {X Y : SchFT K} (f : X ⟶ Y) :
    ((N K).map f.op).comp (Nunit Y) = Nunit X :=
  (naiveScalars K).unit_naturality f

lemma Nbase_unit (f : K →+* L) (X : SchFT K) :
    ((Nbase f).app (op X)).comp (Nunit X) =
      (Nunit (X.baseChange (Sp.map f))).comp (Cx.single.map 0 f.toAddMonoidHom) :=
  (naiveScalars_maps f X).unit

attribute [local irreducible] Betti.coeffUnit

lemma NtoHol_unit (X : SchFT K) :
    ((NtoHol σ).app (op X)).comp (Nunit X) =
      ((toHol σ).app (op X)).comp
        ((Betti.coeffUnit _ _).comp (Cx.single.map 0 σ.toAddMonoidHom)) := by
  refine ((compareSpaces_scalar σ X).unit).trans ?_
  rw [Scalar.unit_eq]
  rfl

end Geo
end OAI.NumberTheory.Transcendence
