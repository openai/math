module

public import OAI.NumberTheory.Transcendence.Geo.Log.Analyzed
public import OAI.NumberTheory.Transcendence.Geo.Log.Compact

/-!
# Analytic log forms for a good pair

Pull back the algebraic (divisorial) log structure. With plotted
holomorphic germs as coefficient sheaf. Functoriality and comparisons
(on complexes; scalars; form-degree cutoff).

For performance consider:

    open OAI.NumberTheory.Transcendence
    open Analytic DiffSpace
    attribute [local irreducible]
      derived sections into
      derivedF sectionsF incF leF intoF incΓF leΓF
      LogFam.space LogFam.Map.space LogFam.spaceScalar
      PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar Geo.compareMap
      SnPair.holSpace SnPair.Hom.holMap SnPair.holScalar
      SnPair.holCompare SnPair.holJ SnPair.holForget
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Analytic DiffSpace LogFam

namespace SnPair

variable {S : Scheme.{0}} {X Y : SnPair S}

abbrev analysis (X : SnPair S) (s : S.pt ℂ) := X.family.analyzed s

@[implicit_reducible]
def holSpace (X : SnPair S) (s : S.pt ℂ) := (X.analysis s).space

def holScalar (X : SnPair S) (s : S.pt ℂ) : (X.holSpace s).Scalar ℂ :=
  (X.analysis s).scalar

def holCompare (X : SnPair S) (s : S.pt ℂ) : X.holSpace s ⟶ X.family.space :=
  (X.analysis s).comparison

def Hom.holMap (f : X ⟶ Y) (s : S.pt ℂ) : X.holSpace s ⟶ Y.holSpace s :=
  (X.analysis s).map _ f.log

open Analyzed

def holJ (X : SnPair S) (s : S.pt ℂ) :
    (X.U.π.anPlot s).holSpace ⟶ X.holSpace s :=
  (ordinary X.U s).map _ X.logJ

def holForget (X : SnPair S) (s : S.pt ℂ) :
    X.holSpace s ⟶ (X.bar.π.anPlot s).holSpace :=
  (X.analysis s).map (ordinary X.bar s) X.logForget

instance (X : SnPair S) (s : S.pt ℂ) [IsIso X.j] : IsIso (X.holJ s) :=
  inferInstanceAs (IsIso ((ordinary _ _).map (X.analysis s) X.logJ))

lemma holJ_strict (X : SnPair S) (s : S.pt ℂ) :
    (X.holJ s).arrow.toMap.log.IsStrict :=
  (ordinary _ _).map_strict (X.analysis s) X.logJ X.logJ_strict

lemma holJ_compare (X : SnPair S) (s : S.pt ℂ) :
    X.holJ s ≫ X.holCompare s = Geo.compareMap s X.U ≫ X.logJ.space :=
  (ordinary _ _).naturality (X.analysis s) X.logJ

lemma holForget_compare (X : SnPair S) (s : S.pt ℂ) :
    X.holForget s ≫ Geo.compareMap s X.bar = X.holCompare s ≫ X.logForget.space :=
  (X.analysis s).naturality (ordinary X.bar s) X.logForget

variable (s : S.pt ℂ)

lemma holJ_natural (f : X ⟶ Y) :
    ((SFT.anPlotFunctor s).map f.U).holSpace ≫ Y.holJ s =
      X.holJ s ≫ f.holMap s := by
  rw [← ordinary_map]
  rw [holJ, holJ, Hom.holMap]
  erw [← map_comp, ← map_comp]
  exact congrArg _ ((logJNat S).naturality f)

lemma holForget_natural (f : X ⟶ Y) :
    f.holMap s ≫ Y.holForget s =
      X.holForget s ≫ ((SFT.anPlotFunctor s).map f.bar).holSpace := by
  rw [← ordinary_map]
  rw [holForget, holForget, Hom.holMap]
  erw [← map_comp, ← map_comp]
  exact congrArg _ ((logForgetNat S).naturality f)

lemma holJ_forget (X : SnPair S) :
    X.holJ s ≫ X.holForget s = ((SFT.anPlotFunctor s).map X.j).holSpace := by
  erw [holJ, holForget, ← map_comp, logJ_logForget]
  exact ordinary_map X.j

end SnPair

attribute [local implicit_reducible] SnPair.openF SnPair.barF
attribute [local instance] Cx.ScalarF.comp'

namespace Geo

variable {K : Type} [CommRing K]

section

variable (σ : K →+* ℂ)

/-- Diagram of analytical log spaces. -/
@[implicit_reducible]
def logHolSpaces : SNC K ⥤ DiffSpace where
  obj X := X.holSpace (Sp.pt σ)
  map f := f.holMap (Sp.pt σ)
  map_id X :=
    (congrArg ((X.analysis _).map _) ((SnPair.log _).map_id X)).trans
      (X.analysis _).map_id
  map_comp {X Y Z} f g :=
    (congrArg ((X.analysis _).map _) ((SnPair.log _).map_comp f g)).trans
      ((X.analysis _).map_comp (Y.analysis _) (Z.analysis _) f.log g.log)

def logHolScalars : Scalars (logHolSpaces σ) ℂ where
  app X := X.holScalar _
  natural {X Y} f := (X.analysis _).map_scalar (Y.analysis _) f.log

def compareLogSpaces :
    logHolSpaces σ ⟶ spaces (SnPair.log (Sp K)) where
  app X := X.holCompare _
  naturality X Y f := (X.analysis _).naturality (Y.analysis _) f.log

lemma compareLogSpaces_scalar :
    (spaceScalars (SnPair.log (Sp K)) (LogSch.spScalars K)).Maps
      (logHolScalars σ) σ (compareLogSpaces σ) :=
  fun X => (X.analysis _).comparison_scalar _ _ (LogSch.eval_spScalars σ)

def spacesOpenHol : SnPair.openF (Sp K) ⋙ holSpaces σ ⟶ logHolSpaces σ where
  app X := X.holJ _
  naturality _ _ f := SnPair.holJ_natural _ f

lemma spacesOpenHol_scalar :
    (logHolScalars σ).Maps ((holScalars σ).reindex (SnPair.openF _))
      (RingHom.id ℂ) (spacesOpenHol σ) :=
  fun X => (Analyzed.ordinary _ _).map_scalar (X.analysis _) X.logJ

def spacesBarHol : logHolSpaces σ ⟶ SnPair.barF (Sp K) ⋙ holSpaces σ where
  app X := X.holForget _
  naturality _ _ f := SnPair.holForget_natural _ f

lemma spacesBarHol_scalar :
    ((holScalars σ).reindex (SnPair.barF _)).Maps (logHolScalars σ)
      (RingHom.id ℂ) (spacesBarHol σ) :=
  fun X => (X.analysis _).map_scalar (Analyzed.ordinary _ _) X.logForget

end

attribute [local irreducible]
  derived sections into
  derivedF sectionsF incF leF intoF incΓF leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar Geo.compareMap
  SnPair.holSpace SnPair.Hom.holMap SnPair.holScalar
  SnPair.holCompare SnPair.holJ SnPair.holForget

variable (F : Theory) (σ : K →+* ℂ)

@[implicit_reducible]
def logHol : (SNC K)ᵒᵖ ⥤ Cx := F.eval (logHolSpaces σ)

instance : Cx.ScalarF ℂ (logHol F σ) := F.scalars (logHolScalars σ)

def logsToHol : Cx.NatX (logs F K) (logHol F σ) :=
  F.nat (compareLogSpaces σ)

lemma logsToHol_semi : (logsToHol F σ).Semilinear σ :=
  F.semi_nat (compareLogSpaces_scalar σ)

def logHolOpen : Cx.NatX (logHol F σ) ((SnPair.openF (Sp K)).op ⋙ plotted F σ) :=
  F.nat (spacesOpenHol σ)

lemma logHolOpen_linear : (logHolOpen F σ).Linear ℂ :=
  F.semi_nat (spacesOpenHol_scalar σ)

lemma logsToHol_open :
    (logHolOpen F σ).comp (logsToHol F σ) =
      ((comparePlotted F σ).whisker (SnPair.openF _).op).comp (logsOpen F K) :=
  Cx.NatX.ext fun X => (F.map_comp _ _).symm.trans
    ((congrArg F.map (X.unop.holJ_compare (Sp.pt σ))).trans (F.map_comp _ _))

lemma logHolOpen_qiso_of_isIso (X : SNC K) [IsIso X.j] :
    ((logHolOpen F σ).app (.op X)).Qiso :=
  Cx.iso_qiso (asIso ((F.eval (𝟭 DiffSpace)).map (X.holJ (Sp.pt σ)).op))

def logHolBar : Cx.NatX ((SnPair.barF (Sp K)).op ⋙ plotted F σ) (logHol F σ) :=
  F.nat (spacesBarHol σ)

lemma logHolBar_linear : (logHolBar F σ).Linear ℂ :=
  F.semi_nat (spacesBarHol_scalar σ)

lemma logsToHol_bar :
    (logHolBar F σ).comp ((comparePlotted F σ).whisker (SnPair.barF _).op) =
      (logsToHol F σ).comp (logsBar F K) :=
  Cx.NatX.ext fun X => (F.map_comp _ _).symm.trans
    ((congrArg F.map (X.unop.holForget_compare (Sp.pt σ))).trans (F.map_comp _ _))

lemma logHolOpen_bar (X : SNC K) :
    ((logHolOpen F σ).app (.op X)).comp ((logHolBar F σ).app (.op X)) =
      (plotted F σ).map X.j.op :=
  (F.map_comp _ _).symm.trans (congrArg F.map (SnPair.holJ_forget (Sp.pt σ) X))

variable {F G : Theory} (u : TheoryMap F G)

def logHolMap (u : TheoryMap F G) (σ : K →+* ℂ) :
    Cx.NatX (logHol F σ) (logHol G σ) :=
  u.eval (logHolSpaces σ)

lemma logHolMap_linear : (logHolMap u σ).Linear ℂ :=
  u.eval_linear (logHolScalars σ)

lemma logHolMap_compare :
    (logsToHol G σ).comp (logsMap u K) = (logHolMap u σ).comp (logsToHol F σ) :=
  u.eval_nat (compareLogSpaces σ)

lemma logHolMap_open :
    (logHolOpen G σ).comp (logHolMap u σ) =
      ((plottedMap u σ).whisker (SnPair.openF _).op).comp (logHolOpen F σ) :=
  u.eval_nat (spacesOpenHol σ)

lemma logHolMap_bar :
    (logHolBar G σ).comp ((plottedMap u σ).whisker (SnPair.barF _).op) =
      (logHolMap u σ).comp (logHolBar F σ) :=
  u.eval_nat (spacesBarHol σ)

lemma logHolMap_comp {H : Theory} (v : TheoryMap G H) :
    logHolMap (v.comp u) σ = (logHolMap v σ).comp (logHolMap u σ) := rfl

lemma plottedMap_comp {H : Theory} (v : TheoryMap G H) :
    plottedMap (v.comp u) σ = (plottedMap v σ).comp (plottedMap u σ) := rfl

/-! ## Particular theories -/

abbrev LogHol := logHol derived σ

abbrev LogtoHol : Cx.NatX (Log K) (LogHol σ) := logsToHol derived σ

abbrev LogHolOpen : Cx.NatX (LogHol σ) ((SnPair.openF _).op ⋙ Hol σ) :=
  logHolOpen derived σ

lemma LogtoHol_semi : (LogtoHol σ).Semilinear σ := logsToHol_semi _ _

lemma LogtoHol_open :
    (LogHolOpen σ).comp (LogtoHol σ) =
      ((NtoHol σ).whisker (SnPair.openF _).op).comp (LogOpen K) :=
  logsToHol_open derived σ

abbrev HolF (σ : K →+* ℂ) (p : ℤ) := plotted (derivedF p) σ

abbrev Holinc (σ : K →+* ℂ) (p : ℤ) :
    Cx.NatX (HolF σ p) (Hol σ) :=
  plottedMap (incF p) σ

abbrev Holle (σ : K →+* ℂ) {p q : ℤ} (h : p ≤ q) :
    Cx.NatX (HolF σ q) (HolF σ p) :=
  plottedMap (leF h) σ

lemma Holinc_linear (p : ℤ) : (Holinc σ p).Linear ℂ := plottedMap_linear σ (incF p)

lemma Holinc_le {p q : ℤ} (h : p ≤ q) :
    (Holinc σ p).comp (Holle σ h) = Holinc σ q :=
  congrArg (fun u => plottedMap u σ) (incF_leF h)

lemma Hol_isGE (X : (SchFT K)ᵒᵖ) : ((Hol σ).obj X).IsGE 0 :=
  derived_isGE ((holSpaces σ).obj X.unop)

lemma HolF_isGE (p : ℤ) (X : (SchFT K)ᵒᵖ) : ((HolF σ p).obj X).IsGE p :=
  derivedF_isGE ((holSpaces σ).obj X.unop) p

lemma Holinc_qiso {p : ℤ} (h : p ≤ 0) (X : (SchFT K)ᵒᵖ) :
    ((Holinc σ p).app X).Qiso :=
  incF_qiso ((holSpaces σ).obj X.unop) h

abbrev LogHolF (σ : K →+* ℂ) (p : ℤ) := logHol (derivedF p) σ

abbrev LogHolinc (σ : K →+* ℂ) (p : ℤ) :
    Cx.NatX (LogHolF σ p) (LogHol σ) :=
  logHolMap (incF p) σ

abbrev LogHolle (σ : K →+* ℂ) {p q : ℤ} (h : p ≤ q) :
    Cx.NatX (LogHolF σ q) (LogHolF σ p) :=
  logHolMap (leF h) σ

lemma LogHolinc_linear (p : ℤ) : (LogHolinc σ p).Linear ℂ := logHolMap_linear σ (incF p)

lemma LogHolinc_le {p q : ℤ} (h : p ≤ q) :
    (LogHolinc σ p).comp (LogHolle σ h) = LogHolinc σ q :=
  congrArg (fun u => logHolMap u σ) (incF_leF h)

lemma LogHol_isGE (X : (SNC K)ᵒᵖ) : ((LogHol σ).obj X).IsGE 0 :=
  derived_isGE ((logHolSpaces σ).obj X.unop)

lemma LogHolF_isGE (p : ℤ) (X : (SNC K)ᵒᵖ) : ((LogHolF σ p).obj X).IsGE p :=
  derivedF_isGE ((logHolSpaces σ).obj X.unop) p

lemma LogHolinc_qiso {p : ℤ} (h : p ≤ 0) (X : (SNC K)ᵒᵖ) :
    ((LogHolinc σ p).app X).Qiso :=
  incF_qiso ((logHolSpaces σ).obj X.unop) h

end Geo
end OAI.NumberTheory.Transcendence
