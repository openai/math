module

public import OAI.NumberTheory.Transcendence.Deligne.DiagonalWeight
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedLog
public import OAI.NumberTheory.Transcendence.PeriodRelations.GoodPair.Basic

/-!
# Compactification recipe for proper good pairs

API for the direct Deligne computation on cells of proper (not necessarily
projective) good pairs. Much is ported from Geo/Log/{Compact,LogHol},
Geo/Deligne/{MixedLog,CompactRecipe,DiagonalWeight} (and see also
PeriodRelations/Cal/Pole/Spec).

* Same log functors, here on the larger category.
* Same convolution recipe and analytic comparison.
* `Calibration` node, including strictness. `StrictProper` convenience.
* Also GAGA and purity interfaces.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations

/-! ### Log forms -/

namespace Compactification

abbrev Pairs (K : Type) [CommRing K] := GoodPair (Sp K)

open LogFam LogSch DiffSpace Geo

attribute [local implicit_reducible] GoodPair.openF
attribute [local instance] Cx.ScalarF.comp'

variable (F : Theory)
variable {K : Type} [CommRing K]

@[implicit_reducible]
def logs (F : Theory) (K : Type) [CommRing K] : (Pairs K)ᵒᵖ ⥤ Cx :=
  LogFam.eval F (GoodPair.log (Sp K))

instance : Cx.ScalarF K (logs F K) :=
  evalScalar F _ (spScalars K)

def logsOpen (F : Theory) (K : Type) [CommRing K] :
    Cx.NatX (logs F K) ((GoodPair.openF (Sp K)).op ⋙ naive F K) :=
  (DMap.ofHom (GoodPair.logJNat (Sp K))).eval F

lemma logsOpen_linear : (logsOpen F K).Linear K :=
  (DMap.ofHom (GoodPair.logJNat (Sp K))).eval_linear F (spScalars K)

lemma logsOpen_qiso_of_isIso (X : Pairs K) [IsIso X.j] :
    ((logsOpen F K).app (op X)).Qiso := by
  have := Map.isIso_eval F X.logJ
  exact Cx.iso_qiso (asIso (X.logJ.eval F))

variable {F G : Theory} (w : TheoryMap F G)

def logsMap (w : TheoryMap F G) (K : Type) [CommRing K] :
    Cx.NatX (logs F K) (logs G K) :=
  evalMap w (GoodPair.log (Sp K))

lemma logsMap_linear : (logsMap w K).Linear K :=
  evalMap_linear w (GoodPair.log (Sp K)) (spScalars K)

lemma logsMap_open :
    (logsOpen G K).comp (logsMap w K) =
      ((naiveMap w K).whisker (GoodPair.openF _).op).comp (logsOpen F K) :=
  (DMap.ofHom (GoodPair.logJNat (Sp K))).eval_nat w

/-- Derived global sections of logarithmic forms. -/
abbrev Log (K : Type) [CommRing K] := logs derived K

abbrev LogOpen (K : Type) [CommRing K] :
    Cx.NatX (Log K) ((GoodPair.openF (Sp K)).op ⋙ N K) :=
  logsOpen derived K

lemma LogOpen_linear : (LogOpen K).Linear K := logsOpen_linear _

abbrev LogF (K : Type) [CommRing K] (p : ℤ) := logs (derivedF p) K

abbrev Loginc (K : Type) [CommRing K] (p : ℤ) :
    Cx.NatX (LogF K p) (Log K) :=
  logsMap (incF p) K

lemma Loginc_linear (p : ℤ) : (Loginc K p).Linear K := logsMap_linear (incF p)

end Compactification

open Analytic DiffSpace LogFam

namespace GoodPair

variable {S : Scheme.{0}} {X Y : GoodPair S}

abbrev analysis (X : GoodPair S) (s : S.pt ℂ) := X.family.analyzed s

@[implicit_reducible]
def holSpace (X : GoodPair S) (s : S.pt ℂ) := (X.analysis s).space

def holScalar (X : GoodPair S) (s : S.pt ℂ) : (X.holSpace s).Scalar ℂ :=
  (X.analysis s).scalar

def holCompare (X : GoodPair S) (s : S.pt ℂ) : X.holSpace s ⟶ X.family.space :=
  (X.analysis s).comparison

def Hom.holMap (f : X ⟶ Y) (s : S.pt ℂ) : X.holSpace s ⟶ Y.holSpace s :=
  (X.analysis s).map _ f.log

open Analyzed

def holJ (X : GoodPair S) (s : S.pt ℂ) :
    (X.U.π.anPlot s).holSpace ⟶ X.holSpace s :=
  (ordinary X.U s).map _ X.logJ

def holForget (X : GoodPair S) (s : S.pt ℂ) :
    X.holSpace s ⟶ (X.bar.π.anPlot s).holSpace :=
  (X.analysis s).map (ordinary X.bar s) X.logForget

instance (X : GoodPair S) (s : S.pt ℂ) [IsIso X.j] : IsIso (X.holJ s) :=
  inferInstanceAs (IsIso ((ordinary _ _).map (X.analysis s) X.logJ))

lemma holJ_strict (X : GoodPair S) (s : S.pt ℂ) :
    (X.holJ s).arrow.toMap.log.IsStrict :=
  (ordinary _ _).map_strict (X.analysis s) X.logJ X.logJ_strict

lemma holJ_compare (X : GoodPair S) (s : S.pt ℂ) :
    X.holJ s ≫ X.holCompare s = Geo.compareMap s X.U ≫ X.logJ.space :=
  (ordinary _ _).naturality (X.analysis s) X.logJ

lemma holForget_compare (X : GoodPair S) (s : S.pt ℂ) :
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

lemma holJ_forget (X : GoodPair S) :
    X.holJ s ≫ X.holForget s = ((SFT.anPlotFunctor s).map X.j).holSpace := by
  erw [holJ, holForget, ← map_comp, logJ_logForget]
  exact ordinary_map X.j

end GoodPair

attribute [local implicit_reducible] GoodPair.openF GoodPair.barF
attribute [local instance] Cx.ScalarF.comp'

namespace Compactification

open Geo

variable {K : Type} [CommRing K]

section

variable (σ : K →+* ℂ)

/-- Diagram of analytical log spaces. -/
@[implicit_reducible]
def logHolSpaces : Pairs K ⥤ DiffSpace where
  obj X := X.holSpace (Sp.pt σ)
  map f := f.holMap (Sp.pt σ)
  map_id X :=
    (congrArg ((X.analysis _).map _) ((GoodPair.log _).map_id X)).trans
      (X.analysis _).map_id
  map_comp {X Y Z} f g :=
    (congrArg ((X.analysis _).map _) ((GoodPair.log _).map_comp f g)).trans
      ((X.analysis _).map_comp (Y.analysis _) (Z.analysis _) f.log g.log)

def logHolScalars : Scalars (logHolSpaces σ) ℂ where
  app X := X.holScalar _
  natural {X Y} f := (X.analysis _).map_scalar (Y.analysis _) f.log

def compareLogSpaces :
    logHolSpaces σ ⟶ spaces (GoodPair.log (Sp K)) where
  app X := X.holCompare _
  naturality X Y f := (X.analysis _).naturality (Y.analysis _) f.log

lemma compareLogSpaces_scalar :
    (spaceScalars (GoodPair.log (Sp K)) (LogSch.spScalars K)).Maps
      (logHolScalars σ) σ (compareLogSpaces σ) :=
  fun X => (X.analysis _).comparison_scalar _ _ (LogSch.eval_spScalars σ)

def spacesOpenHol : GoodPair.openF (Sp K) ⋙ holSpaces σ ⟶ logHolSpaces σ where
  app X := X.holJ _
  naturality _ _ f := GoodPair.holJ_natural _ f

lemma spacesOpenHol_scalar :
    (logHolScalars σ).Maps ((holScalars σ).reindex (GoodPair.openF _))
      (RingHom.id ℂ) (spacesOpenHol σ) :=
  fun X => (Analyzed.ordinary _ _).map_scalar (X.analysis _) X.logJ

end

attribute [local irreducible]
  derived sections into
  derivedF sectionsF incF leF intoF incΓF leΓF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar Geo.compareMap
  GoodPair.holSpace GoodPair.Hom.holMap GoodPair.holScalar
  GoodPair.holCompare GoodPair.holJ GoodPair.holForget

variable (F : Theory) (σ : K →+* ℂ)

@[implicit_reducible]
def logHol : (Pairs K)ᵒᵖ ⥤ Cx := F.eval (logHolSpaces σ)

instance : Cx.ScalarF ℂ (logHol F σ) := F.scalars (logHolScalars σ)

def logsToHol : Cx.NatX (logs F K) (logHol F σ) :=
  F.nat (compareLogSpaces σ)

lemma logsToHol_semi : (logsToHol F σ).Semilinear σ :=
  F.semi_nat (compareLogSpaces_scalar σ)

def logHolOpen : Cx.NatX (logHol F σ) ((GoodPair.openF (Sp K)).op ⋙ plotted F σ) :=
  F.nat (spacesOpenHol σ)

lemma logHolOpen_linear : (logHolOpen F σ).Linear ℂ :=
  F.semi_nat (spacesOpenHol_scalar σ)

lemma logsToHol_open :
    (logHolOpen F σ).comp (logsToHol F σ) =
      ((comparePlotted F σ).whisker (GoodPair.openF _).op).comp (logsOpen F K) :=
  Cx.NatX.ext fun X => (F.map_comp _ _).symm.trans
    ((congrArg F.map (X.unop.holJ_compare (Sp.pt σ))).trans (F.map_comp _ _))

lemma logHolOpen_qiso_of_isIso (X : Pairs K) [IsIso X.j] :
    ((logHolOpen F σ).app (.op X)).Qiso :=
  Cx.iso_qiso (asIso ((F.eval (𝟭 DiffSpace)).map (X.holJ (Sp.pt σ)).op))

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
      ((plottedMap u σ).whisker (GoodPair.openF _).op).comp (logHolOpen F σ) :=
  u.eval_nat (spacesOpenHol σ)

abbrev LogHol := logHol derived σ

abbrev LogtoHol : Cx.NatX (Log K) (LogHol σ) := logsToHol derived σ

abbrev LogHolOpen : Cx.NatX (LogHol σ) ((GoodPair.openF _).op ⋙ Hol σ) :=
  logHolOpen derived σ

lemma LogtoHol_semi : (LogtoHol σ).Semilinear σ := logsToHol_semi _ _

lemma LogtoHol_open :
    (LogHolOpen σ).comp (LogtoHol σ) =
      ((NtoHol σ).whisker (GoodPair.openF _).op).comp (LogOpen K) :=
  logsToHol_open derived σ

abbrev LogHolF (σ : K →+* ℂ) (p : ℤ) := logHol (derivedF p) σ

abbrev LogHolinc (σ : K →+* ℂ) (p : ℤ) :
    Cx.NatX (LogHolF σ p) (LogHol σ) :=
  logHolMap (incF p) σ

lemma LogHolinc_linear (p : ℤ) : (LogHolinc σ p).Linear ℂ := logHolMap_linear σ (incF p)

end Compactification

namespace Compactification

open Geo Cell GoodPair Function

variable {K : Type} [Field K] (s : K →+* ℂ) (A : Cell (Pairs K))

local notation "U" => GoodPair.openF (Sp K)

abbrev inside := A.map U

lemma smooth_inside (i) : Smooth ((inside A).X i).π :=
  show Smooth (A.X i).U.π from inferInstance

def opening (K : Type) [Field K] :
    GoodPair.openF (Sp K) ⟶ GoodPair.barF (Sp K) where
  app X := X.j
  naturality _ _ f := f.comm

/-! ### Weight side -/

section
variable (R : Type) [CommRing R]
abbrev j := (anSites s).preMap (opening _)
abbrev B := ((anSites s).pre U).constants R
abbrev RJ := (j s).Rpush (B s R)
abbrev P := (RJ s R).Rsections

/-- Compactification-side total complex with coefficients R. -/
abbrev total := A.coh (P s R)

-- The three increasing filtrations
abbrev L := Deligne.DiagonalWeight.column A (P s R)
abbrev truncationMap (m : ℤ) := A.cohNat ((RJ s R).truncLE m).ι.rg
abbrev T (m : ℤ) : (total s A R).Subcomplex := (truncationMap s A R m).range
def diagonal (m : ℤ) : (total s A R).Subcomplex :=
  ⨆ p, L s A R p ⊓ T s A R (m-p)

abbrev leray := A.cohNat ((j s).leray (B s R))

def transport (n : ℤ) : (inside A).HB (Sp.pt s) R n →+ (total s A R).H n :=
  ((leray s A R).H n).comp
    (((A.cohMapIso U (anGod s R)).hom.H n).comp
      ((inside A).betSh (SFT.anFunctor (Sp.pt s)) R n))

variable {R} {S : Type} [CommRing S]

/-- Changing coefficients via derived pushforward. -/
abbrev changeCoefficients (a : R →+* S) : total s A R ⟶ₖ total s A S :=
  A.cohNat ((Coeffs.Hom.const _ (Cx.single.map 0 a.toAddMonoidHom)).Rpush (j s)).rg

end

structure Filtration (R : Type) [CommRing R] : Prop where
  monoL : Monotone (L s A R)
  monoT : Monotone (T s A R)
  mono : Monotone (diagonal s A R)
  linear (m : ℤ) : (truncationMap s A R m).Linear R
  injective (m n : ℤ) : Injective ((truncationMap s A R m).f n)
  stableL (p : ℤ) : (L s A R p).Stable R
  stableT (m : ℤ) : (T s A R m).Stable R
  stable (m : ℤ) : (diagonal s A R m).Stable R
  component (m : ℤ) {n : ℤ} (x : (total s A R).E n) :
    x ∈ diagonal s A R m n ↔ ∀ i q, x.val i q ∈ Set.range
      (((((RJ s R).obj (A.X i)).truncLE (m+A.deg i)).ι.rg).f q)
  leray_qiso : (leray s A R).Qiso
  bijective (n : ℤ) : Bijective (transport s A R n)
  smul (n : ℤ) (r : R) (y) : transport s A R n (r • y) = r • transport s A R n y
  coefficients {S : Type} [CommRing S] (a : R →+* S) (n : ℤ) (y) :
    transport s A S n ((inside A).coeffB (Sp.pt s) n a y) =
      (changeCoefficients s A a).H n (transport s A R n y)

/-! ### Analytic sheaves -/

abbrev onBar := (anSites s).pre (GoodPair.barF _)
abbrev onU := (anSites s).pre U

@[implicit_reducible] def logarithmic : Coeffs (onBar s) :=
  deRham.coeffs (logHolSpaces s)

def pole : (logarithmic s).WFil := weightCoeffs _

abbrev plots := U ⋙ SFT.anPlotFunctor (Sp.pt s)

@[implicit_reducible] def hol : Coeffs (onU s) :=
  PlotCat.holForms.cx.pre (plots s)

def logOpen : (logarithmic s).Arrow (hol s) :=
  deRham.nat (spacesOpenHol s)

def co : (B s ℂ).Hom (hol s) :=
  PlotCat.holConst.single.pre (plots s)

lemma logOpen_base : (logOpen s).base = j s := rfl

instance : (logarithmic s).Scalar ℂ := deRham.scalars (logHolScalars s)
instance : (hol s).Scalar ℂ := deRham.scalars ((holScalars s).reindex U)

abbrev via := (j s).Rpush (hol s)

abbrev PB : (RJ s ℂ).Hom (via s) := (co s).Rpush (j s)
abbrev PL : (logarithmic s).Hom (via s) := (j s).Radjoint (logOpen s) (logOpen_base s)

set_option maxHeartbeats 800000 in
def Match (n : ℤ) (z : (A.coh (LogHol s)).H n) (x : (inside A).HB (Sp.pt s) ℂ n) : Prop :=
  (PL s).hcell A n z = (PB s).hcell A n (transport s A ℂ n x)

/-! ### Cell recipe -/

def viaLog (n : ℤ) : (A.coh (Log K)).H n → (inside A).HD n :=
  fun z => (inside A).fromN n ((A.cohAlong U (LogOpen K)).H n z)

/-- Underlying comparisons on compactifications and interiors. `PL` and `PB`
are quasi-isomorphisms; to match a Betti class, go via constant sheaf
and Leray (`transport`), match via `PB` and `PL` after derived sections
and simple complex. Equivalently restrict to interiors. -/
structure Comparisons : Prop where
  algebraic : (A.cohAlong U (LogOpen K)).Qiso
  deRham (n) : Bijective (viaLog A n)
  analytic : (A.cohAlong U (LogHolOpen s)).Qiso
  cellB : (A.cohNat (PB s).rg).Qiso
  cellL : (A.cohNat (PL s).rg).Qiso
  match_iff (n z x) :
    Match s A n z x ↔ (A.cohAlong U (LogHolOpen s)).H n z =
      ((inside A).cohNat (toHol s)).H n
        ((inside A).betSh (SFT.anFunctor (Sp.pt s)) ℂ n x)
  period (n z x) :
    (inside A).period s n (viaLog A n z) = x ↔
      Match s A n ((A.cohNat (LogtoHol s)).H n z) x

structure Recipe : Prop extends Comparisons s A where
  hodge (n p x) : x ∈ (inside A).F s n p ↔
    ∃ z, Match s A n ((A.cohNat (LogHolinc s p)).H n z) x
  strict (n p) : Injective ((A.cohNat (LogHolinc s p)).H n)
  filtration (n p x) : x ∈ (inside A).FD n p ↔
    ∃ z, viaLog A n ((A.cohNat (Loginc K p)).H n z) = x
  strictD (n p) : Injective ((A.cohNat (Loginc K p)).H n)
  laws (R : Type) [CommRing R] : Filtration s A R
  weight (R : Type) [Field R] (_ : R →+* ℂ) (n w y) :
    y ∈ (inside A).W s R n w ↔
      transport s A R n y ∈ Set.range ((diagonal s A R (w-n)).ι.H n)

structure ComparisonsGlobal : Prop where
  poincare : (co s).Qiso
  pb : (PB s).Qiso
  pl : (PL s).Qiso

/-- Deligne prescription for all cells of proper good pairs. -/
class Calibration : Prop where
  comparisons {K : Type} [Field K] (s : K →+* ℂ) : ComparisonsGlobal s
  recipe {K : Type} [Field K] (s : K →+* ℂ) (A : Cell (Pairs K)) : Recipe s A

/-- E.g. smooth proper singles: strictness for the ordinary Hodge filtration. -/
def StrictProper : Prop :=
  ∀ {K : Type} [Field K] (s : K →+* ℂ) (X : SchFT K) [Smooth X.π] [IsProper X.π]
    (n p : ℤ), Injective (((Ninc K p).app (op X)).H n) ∧
      Injective (((Holinc s p).app (op X)).H n)

/-- GAGA input node (cf. Log/ComparisonSpec). -/
class ToHol : Prop where
  hbc {F : Theory} (hF : IsDR F) {K : Type} [Field K] (s : K →+* ℂ) :
    (logsToHol F s).HBC s
  proper {F : Theory} (hF : IsDR F) {K : Type} [Field K] (s : K →+* ℂ)
    (X : SchFT K) [Smooth X.π] [IsProper X.π] :
    ((comparePlotted F s).app (.op X)).HBC s

end Compactification
end OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Compactification

/-! Purity input node (port of Geo/Kahler/LogPurity). -/

open Analytic
open Form AlgebraicGeometry

namespace SheafLevel

variable {S : Scheme.{0}} (X : GoodPair S) (s : S.pt ℂ)

abbrev weight := (X.holSpace s).diff.weight

abbrev hol : (X.holSpace s).cdga.cx.Arrow (holDiff (X.U.pt s)).cdga.cx :=
  (X.holJ s).forms.cx

abbrev geom := (hol X s).base

abbrev into : (X.holSpace s).cdga.cx.Arrow (sh (X.U.pt s)).cx :=
  (shOfHol _).cx.comp (hol X s)

abbrev compare := (geom X s).Radjoint (into X s) (Geom.comp_id _)

abbrev conj :=
  (shBar (X := X.U.pt s)).cxHom.Rpush (geom X s)

abbrev Opposed : Prop :=
  CxSh.Log.Opposed (weight X s) (compare X s) (conj X s)

end SheafLevel

class Purity : Prop where
  opposed {K : Type} [Field K] (X : Pairs K) (s : (Sp K).pt ℂ) :
    SheafLevel.Opposed X s
  qiso {K : Type} [Field K] (s : K →+* ℂ) : (LogHolOpen s).Qiso

end OAI.NumberTheory.Transcendence.PeriodRelations.Compactification
