module

public import OAI.NumberTheory.Transcendence.Geo.Log.Anti
public import OAI.NumberTheory.Transcendence.Geo.Log.Constants
public import OAI.NumberTheory.Transcendence.Geo.An.ConjNat
import OAI.NumberTheory.Transcendence.Geo.Topos.CxShConst

/-!
# Compatibility between periods at conjugate places

Strict compatibility through the comparison from algebraic de Rham to
plotted holomorphic de Rham, and from Betti sheaf theory.
-/

@[expose] public section
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open DiffSpace Analytic

/-! ### Constants to holomorphic de Rham on plot spaces -/

namespace Analytic.PlotCat

variable {X Y : PlotCat.{0} .hol}

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  derived Scalar.augment

private lemma const_anti (f : C(X, Y)) :
    (CxSh.Arrow.const (TopSite.map f)
      (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)).rg =
      ((Betti.theoryPost (starRingEnd ℂ).toAddMonoidHom).app (op (TopCat.of X))).comp
        ((Betti.sheafTheory ℂ).map (TopCat.ofHom f).op) := by
  let j := Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom
  change _ = (CxSh.Hom.const (TopSite X) j).rg.comp
    (CxSh.Arrow.const (TopSite.map f) (.id _)).rg
  rw [← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp]
  have : (CxSh.Hom.const (TopSite X) j).arrow = CxSh.Arrow.const (.id _) j := rfl
  rw [this, ← CxSh.Arrow.const_comp, Geom.comp_id, Cx.Hom.comp_id]

lemma anti_augment (f : C(X, Y)) (hf : ∀ x, AntiAt f x) :
    (derived.map (antiSpace f hf)).comp (holAugment.app (op Y)) =
      (holAugment.app (op X)).comp
        (((Betti.theoryPost (starRingEnd ℂ).toAddMonoidHom).app (op (TopCat.of X))).comp
          ((Betti.sheafTheory ℂ).map (TopCat.ofHom f).op)) := by
  rw [← const_anti f]
  exact (antiSpace_scalar f hf).augment

end Analytic.PlotCat

namespace Geo

open PlotCat

variable {S : Scheme.{0}} {s t : S.pt ℂ}

def conjMap (X : SFT S) (h : s.conj = t) :
    (X.π.anPlot s).holSpace ⟶ (X.π.anPlot t).holSpace :=
  antiSpace ⟨_, (X.anConj h).continuous⟩ (X.antiAt_anConj h)

lemma conjMap_compare (X : SFT S) (h : s.conj = t) :
    conjMap X h ≫ compareMap t X = compareMap s X := by
  apply DiffSpace.hom_ext
  apply PLRingSh.Arrow.ext_inj
  · exact PrelogSh.units_injective _
  · exact TopSite.geom_ext fun z => z.1.support_conj
  · exact X.π.antiMap_anHolMap h

attribute [local irreducible]
  derived
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar
  compareMap antiSpace
  holAugment CxSh.sectionCx CxSh.god CxSh.Arrow.rg Betti.theoryPost

lemma conjMap_scalar (X : SFT S) (h : s.conj = t) :
    (X.π.anPlot t).holScalar.Maps (X.π.anPlot s).holScalar (starRingEnd ℂ) (conjMap X h) :=
  antiSpace_scalar _ _

lemma conjMap_inv (X : SFT S) (h : s.conj = t) :
    conjMap X h ≫ conjMap X (Scheme.pt.conj_symm h) = 𝟙 _ :=
  antiSpace_inv _ _ _ _ (X.anConj h).symm_apply_apply

lemma conjMap_naturality {X Y : SFT S} (h : s.conj = t) (f : X ⟶ Y) :
    ((SFT.anPlotFunctor s).map f).holSpace ≫ conjMap Y h =
      conjMap X h ≫ ((SFT.anPlotFunctor t).map f).holSpace :=
  antiSpace_square _ _ _ _ _ _ (fun x => (f.pt_anConj h x).symm)

/-! ### Conjugate spaces -/

variable {K : Type} [CommRing K]
variable {σ τ : K →+* ℂ} (h : (Sp.pt σ).conj = Sp.pt τ)

def holSpacesConj (h : (Sp.pt σ).conj = Sp.pt τ) :
    holSpaces σ ⟶ holSpaces τ where
  app X := conjMap X h
  naturality _ _ f := conjMap_naturality h f

lemma holSpacesConj_inv :
    holSpacesConj h ≫ holSpacesConj (Scheme.pt.conj_symm h) = 𝟙 _ :=
  NatTrans.ext (funext fun X => conjMap_inv X h)

instance : IsIso (holSpacesConj h) :=
  ⟨_, holSpacesConj_inv h, holSpacesConj_inv (Scheme.pt.conj_symm h)⟩

lemma holSpacesConj_scalar :
    (holScalars τ).Maps (holScalars σ) (starRingEnd ℂ) (holSpacesConj h) :=
  fun X => conjMap_scalar X h

lemma holSpacesConj_compare :
    holSpacesConj h ≫ compareSpaces τ = compareSpaces σ :=
  NatTrans.ext (funext fun X => conjMap_compare X h)

/-! ### Applying theories -/

def plottedConj (F : Theory) (h : (Sp.pt σ).conj = Sp.pt τ) :
    Cx.NatX (plotted F τ) (plotted F σ) :=
  F.nat (holSpacesConj h)

variable (F : Theory)

lemma plottedConj_inv :
    (plottedConj F h).comp (plottedConj F (Scheme.pt.conj_symm h)) = .id _ := by
  rw [plottedConj, plottedConj, ← Theory.nat_comp, holSpacesConj_inv, Theory.nat_id]
  rfl

instance : IsIso (plottedConj F h).toNatTrans :=
  inferInstanceAs (IsIso (F.nat (holSpacesConj h)).toNatTrans)

lemma plottedConj_semi : (plottedConj F h).Semilinear (starRingEnd ℂ) :=
  F.semi_nat (holSpacesConj_scalar h)

lemma plottedConj_compare :
    (plottedConj F h).comp (comparePlotted F τ) = comparePlotted F σ := by
  rw [plottedConj, comparePlotted, ← Theory.nat_comp, holSpacesConj_compare]
  rfl

lemma plottedConj_map {F G : Theory} (u : TheoryMap F G) :
    (plottedConj G h).comp (plottedMap u τ) = (plottedMap u σ).comp (plottedConj F h) :=
  u.eval_nat (holSpacesConj h)

/-- From the conjugate embedding, semilinear. -/
abbrev HolConj (h : (Sp.pt σ).conj = Sp.pt τ) :
    Cx.NatX (Hol τ) (Hol σ) :=
  plottedConj derived h

lemma HolConj_semi : (HolConj h).Semilinear (starRingEnd ℂ) :=
  plottedConj_semi h _

lemma HolConj_compare : (HolConj h).comp (NtoHol τ) = NtoHol σ :=
  plottedConj_compare h _

lemma HolConj_toHol :
    (HolConj h).comp (toHol τ) =
      (toHol σ).comp (((Betti.theoryPost (starRingEnd ℂ).toAddMonoidHom).whisker
        (SFT.anFunctor (Sp.pt σ)).op).comp
        (.ofNatTrans (Functor.whiskerRight (NatTrans.op (SFT.anConjNat h))
          (Betti.sheafTheory ℂ)))) :=
  Cx.NatX.ext fun X =>
    PlotCat.anti_augment (X := X.unop.π.anPlot (Sp.pt σ)) (Y := X.unop.π.anPlot (Sp.pt τ))
      ⟨_, (X.unop.anConj h).continuous⟩ (X.unop.antiAt_anConj h)

end Geo
end OAI.NumberTheory.Transcendence
