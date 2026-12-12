module

public import OAI.NumberTheory.Transcendence.Geo.Log.HolSpace
public import OAI.NumberTheory.Transcendence.Geo.Log.Naive
public import OAI.NumberTheory.Transcendence.Geo.An.PlotFunctor
public import OAI.NumberTheory.Transcendence.Geo.An.Sheaf

/-!
# Comparison from algebraic to holomorphic forms

* For families over schemes, map of spaces.
* `Geo.Hol σ`, cochains on complex point spaces at a given scalar map
  (plotted germs; for general singular schemes intentional).
* `Geo.NtoHol σ`, map of presheaves.
* Compatibility with base change maps, also for general theories.

For performance consider:

    open OAI.NumberTheory.Transcendence Analytic
    attribute [local irreducible]
      DiffSpace.derived DiffSpace.sections DiffSpace.into
      LogFam.space LogFam.Map.space LogFam.spaceScalar
      PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar
      Geo.compareMap

-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Analytic

variable {S T : Scheme.{0}} {s : S.pt ℂ} {t : T.pt ℂ}
variable {K L M : Type} [CommRing K] [CommRing L] [CommRing M]

section
variable {X : Site} {Y : Site} {Z : Site}
variable {A : RingSh X} {B : RingSh Y} {C : RingSh Z}
variable {Q : PrelogSh B} {R : PrelogSh C} {F : DiffSh R}
variable {f : Geom Y X} {g : Geom Z Y}
variable {a : RingSh.Map f A B} {b : RingSh.Map g B C}
variable {φ : (PrelogSh.units A).Map Q a} {ψ : Q.Map R b}

lemma DiffSh.allows_rel_units (dx : ∀ s, F.IsConst (b.rawMap (a.rawMap s))) :
    (rel φ).Allows F ψ := by
  refine allows_rel dx (fun s z => ?_)
  let m := ψ.rawMap (φ.rawMap s) z
  change (F.stalk z).dlog m = 0
  have he : (R.stalk z).α m = b.rawMap (a.rawMap ((PrelogSh.units A).raw s)) z := by
    rw [← φ.comm_raw, ← ψ.comm_raw]; rfl
  have hu : IsUnit ((R.stalk z).α m) := by
    rw [he]
    exact ((Units.isUnit (s _)).map (a _)).map (b z)
  apply hu.smul_eq_zero.mp
  rw [← Diff.dx_α, he]
  exact dx _ z

end

namespace LogFam

section General

variable (A : LogFam (.units S))
variable {Z : Type} [TopologicalSpace Z]
  {R : RingSh (TopSite Z)} [∀ x : Z, Algebra ℂ (R x)] [∀ x : Z, HolRing (R x)] [R.IsHol]
  {P : PrelogSh R} {f : C(Z, A.X)} {a : RingSh.Map (TopSite.map f) A.X.𝒪 R}

def IsOverPoint (a : RingSh.Map (TopSite.map f) A.X.𝒪 R) (s : S.pt ℂ) : Prop :=
  ∀ (g : S.Raw) (z : Z), a.rawMap (A.π.hom.rawMap g) z = algebraMap ℂ _ (s.eval g)

variable {A}

lemma IsOverPoint.allows (h : A.IsOverPoint a s) (φ : A.log.Map P a) :
    A.diff.Allows (DiffSh.hol P) φ := by
  refine DiffSh.allows_rel_units fun g z => ?_
  change ((DiffSh.hol P).stalk z).dx (a.rawMap (A.π.hom.rawMap g) z) = 0
  rw [h g z]
  exact DiffSh.hol_over P _ z

/-- Comparison whenever the ringed-space map is over the point and
there is an extension to a prelog map. -/
def IsOverPoint.space (h : A.IsOverPoint a s) (φ : A.log.Map P a) :
    DiffSpace.hol P ⟶ A.space :=
  ⟨φ.bundle.arrow, h.allows φ⟩

lemma IsOverPoint.scalar (h : A.IsOverPoint a s) (φ : A.log.Map P a)
    (α : K →+* S.𝒪.Sections) (σ : K →+* ℂ)
    (he : ∀ r, s.eval (fun x => α r x ()) = σ r) :
    (A.spaceScalar α).Maps (DiffSpace.holScalar P) σ (h.space φ) := by
  intro r
  ext z
  rw [← he]
  exact h (fun x => α r x ()) z

end General

lemma anUnit_isOverPoint (A : LogFam (.units S)) (s : S.pt ℂ) :
    A.IsOverPoint (A.π.hom.anUnit s) s :=
  fun g z => A.π.hom.anRaw_base z g

lemma anHolMap_isOverPoint (A : LogFam (.units S)) (s : S.pt ℂ) :
    A.IsOverPoint (A.π.hom.anHolMap s) s := by
  intro g z
  change A.π.hom.anHolOs z (A.π.hom.anRaw s (A.π.hom.rawMap g) z) = _
  rw [Scheme.Hom.anRaw_base]
  exact (A.π.hom.anHolOs z).commutes _

end LogFam

lemma LogSch.eval_spScalars (σ : K →+* ℂ) (r : K) :
    (Sp.pt σ).eval (fun x => spScalars K r x ()) = σ r := by
  change (Sp.pt σ).eval (Scheme.Hom.spCoord (𝟙 _) r) = _
  rw [Scheme.Hom.eval_spCoord, Scheme.pt.pt_id, Sp.toRingHom_pt]

namespace DiffSpace.Theory

variable {J : Type*} [Category* J] {X Y : J ⥤ DiffSpace}

instance (F : Theory) (η : X ⟶ Y) [IsIso η] :
    IsIso (F.nat η).toNatTrans where
  out := by
    refine ⟨(F.nat (inv η)).toNatTrans, ?_, ?_⟩
    · change ((F.nat (inv η)).comp (F.nat η)).toNatTrans = _
      rw [← nat_comp, IsIso.inv_hom_id, nat_id]; rfl
    · change ((F.nat η).comp (F.nat (inv η))).toNatTrans = _
      rw [← nat_comp, IsIso.hom_inv_id, nat_id]; rfl

end DiffSpace.Theory

namespace Geo

open LogFam

/-- From complex plot space to scheme with its naïve algebraic forms. -/
def compareMap (s : S.pt ℂ) (X : SFT S) :
    (X.π.anPlot s).holSpace ⟶ ((ofSFT S).obj X).space :=
  (anHolMap_isOverPoint ((ofSFT S).obj X) s).space
    (P := holLog (((ofSFT S).obj X).π.hom.An s))
    (PrelogSh.unitsMap (X.π.anHolMap s))

lemma compareMap_arrow (s : S.pt ℂ) (X : SFT S) :
    (compareMap s X).arrow = (PrelogSh.unitsMap (X.π.anHolMap s)).bundle.arrow := rfl

lemma compareMap_scalar (s : S.pt ℂ) (X : SFT S)
    (α : K →+* S.𝒪.Sections) (σ : K →+* ℂ)
    (he : ∀ r, s.eval (fun x => α r x ()) = σ r) :
    (((ofSFT S).obj X).spaceScalar α).Maps (X.π.anPlot s).holScalar σ (compareMap s X) :=
  (anHolMap_isOverPoint ((ofSFT S).obj X) s).scalar
    (P := holLog (((ofSFT S).obj X).π.hom.An s))
    (PrelogSh.unitsMap (X.π.anHolMap s)) _ _ he

lemma compareMap_naturality {X : SFT S} {Y : SFT T}
    {u : LogSch.units S ⟶ LogSch.units T}
    (p : ((ofSFT S).obj X).Map ((ofSFT T).obj Y) u)
    (f : X.X ⟶ Y.X) (g : S ⟶ T) (w : f ≫ Y.π = X.π ≫ g)
    (h : g.pt s = t) (e : p.hom.hom = f) :
    (f.anSqPlot g w h).holSpace ≫ compareMap t Y =
      compareMap s X ≫ p.space := by
  cases e
  apply DiffSpace.hom_ext
  apply PLRingSh.Arrow.ext_inj
  · exact PrelogSh.units_injective _
  · exact TopSite.geom_ext fun z => Scheme.pt.support_pt p.hom.hom z.1
  · exact p.hom.hom.anHolMap_naturality g w h

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar
  compareMap

attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

/-! ### Diagrams -/

variable (F : DiffSpace.Theory)
variable (σ : K →+* ℂ) (τ : L →+* ℂ)

@[implicit_reducible]
def holSpaces : SchFT K ⥤ DiffSpace :=
  SFT.anPlotFunctor (Sp.pt σ) ⋙ PlotCat.holSpaces

def holScalars : DiffSpace.Scalars (holSpaces σ) ℂ :=
  PlotCat.holScalars.reindex _

def compareSpaces : holSpaces σ ⟶ naiveSpaces K where
  app X := compareMap (Sp.pt σ) X
  naturality _ _ f := compareMap_naturality
    ((ofSFT _).map f) f.hom (𝟙 _) (by simp) (Scheme.pt.pt_id _) rfl

lemma compareSpaces_scalar : (naiveScalars K).Maps (holScalars σ) σ (compareSpaces σ) :=
  fun X => compareMap_scalar _ X _ σ (LogSch.eval_spScalars σ)

lemma hol_pt_comp {σ : K →+* ℂ} {τ : L →+* ℂ} {f : K →+* L}
    (h : τ.comp f = σ) : (Sp.map f).pt (Sp.pt τ) = Sp.pt σ := by
  simp [← h]

variable (f : K →+* L) (h : τ.comp f = σ)

def holSpacesBase (h : τ.comp f = σ) :
    (SFT.baseChangeFunctor (Sp.map f) ⋙ holSpaces τ) ⟶ holSpaces σ :=
  Functor.whiskerRight (SFT.anPlotBC _ (hol_pt_comp h)) PlotCat.holSpaces

instance : IsIso (holSpacesBase σ τ f h) :=
  inferInstanceAs (IsIso
    (Functor.whiskerRight (SFT.anPlotBC _ (hol_pt_comp h)) PlotCat.holSpaces))

lemma holSpacesBase_scalar :
    (holScalars σ).Maps ((holScalars τ).reindex (SFT.baseChangeFunctor (Sp.map f)))
      (RingHom.id ℂ) (holSpacesBase σ τ f h) :=
  fun X => PlotCat.holScalars.natural ((SFT.anPlotBC _ (hol_pt_comp h)).app X)

lemma compareSpaces_base :
    holSpacesBase σ τ f h ≫ compareSpaces σ =
      Functor.whiskerLeft (SFT.baseChangeFunctor (Sp.map f)) (compareSpaces τ) ≫
        naiveSpacesBase f :=
  NatTrans.ext (funext fun X => compareMap_naturality
    ((naiveCart f).app X)
    (X.cart _).hom (Sp.map f) (X.cart _).over (hol_pt_comp h) rfl)

lemma holSpacesBase_id (X : SchFT K) :
    (holSpacesBase σ σ (RingHom.id K) (by simp)).app X =
      (holSpaces σ).map (naiveRingIdIso X).hom :=
  congrArg PlotCat.holSpaces.map (SFT.anPlotBC_id _ Sp.map_id.symm
    (hol_pt_comp (τ := σ) (by simp)) X)

variable (ρ : M →+* ℂ) (g : L →+* M) (k : ρ.comp g = τ) (l : ρ.comp (g.comp f) = σ)

lemma holSpacesBase_comp (X : SchFT K) :
    (holSpacesBase τ ρ g k).app (X.baseChange (Sp.map f)) ≫
        (holSpacesBase σ τ f h).app X =
      (holSpaces ρ).map (X.baseChangeCompIso _ _ _ (Sp.map_comp g f).symm).hom ≫
        (holSpacesBase σ ρ (g.comp f) l).app X :=
  (PlotCat.holSpaces.map_comp _ _).symm.trans
    ((congrArg PlotCat.holSpaces.map
      (SFT.anPlotBC_comp _ _ _ (Sp.map_comp g f).symm
        (hol_pt_comp k) (hol_pt_comp h) (hol_pt_comp l) X)).trans
      (PlotCat.holSpaces.map_comp _ _))

/-! ### Applying theories -/

@[implicit_reducible]
def plotted : (SchFT K)ᵒᵖ ⥤ Cx :=
  F.eval (holSpaces σ)

instance : Cx.ScalarF ℂ (plotted F σ) :=
  F.scalars (holScalars σ)

def comparePlotted : Cx.NatX (naive F K) (plotted F σ) :=
  F.nat (compareSpaces σ)

lemma comparePlotted_semi : (comparePlotted F σ).Semilinear σ :=
  F.semi_nat (compareSpaces_scalar σ)

def plottedBase (h : τ.comp f = σ) :
    Cx.NatX (plotted F σ) ((SFT.baseChangeFunctor (Sp.map f)).op ⋙ plotted F τ) :=
  F.nat (holSpacesBase σ τ f h)

lemma plottedBase_linear : (plottedBase F σ τ f h).Linear ℂ :=
  F.semi_nat (holSpacesBase_scalar σ τ f h)

instance : IsIso (plottedBase F σ τ f h).toNatTrans :=
  inferInstanceAs (IsIso (F.nat (holSpacesBase σ τ f h)).toNatTrans)

lemma comparePlotted_base :
    (plottedBase F σ τ f h).comp (comparePlotted F σ) =
      ((comparePlotted F τ).whisker (SFT.baseChangeFunctor (Sp.map f)).op).comp
        (naiveBase F f) :=
  (F.nat_comp _ _).symm.trans
    ((congrArg F.nat (compareSpaces_base σ τ f h)).trans (F.nat_comp _ _))

lemma plottedBase_id (X : SchFT K) :
    (plottedBase F σ σ (RingHom.id K) (by simp)).app (op X) =
      (plotted F σ).map (naiveRingIdIso X).hom.op :=
  congrArg F.map (holSpacesBase_id σ X)

lemma plottedBase_comp (X : SchFT K) :
    ((plottedBase F τ ρ g k).app (op (X.baseChange (Sp.map f)))).comp
        ((plottedBase F σ τ f h).app (op X)) =
      ((plotted F ρ).map (X.baseChangeCompIso _ _ _ (Sp.map_comp g f).symm).hom.op).comp
        ((plottedBase F σ ρ (g.comp f) l).app (op X)) :=
  (F.map_comp _ _).symm.trans
    ((congrArg F.map (holSpacesBase_comp σ τ f h ρ g k l X)).trans (F.map_comp _ _))

section

variable {F G : DiffSpace.Theory} (u : DiffSpace.TheoryMap F G)

def plottedMap (u : DiffSpace.TheoryMap F G) (σ : K →+* ℂ) :
    Cx.NatX (plotted F σ) (plotted G σ) :=
  u.eval (holSpaces σ)

lemma plottedMap_linear : (plottedMap u σ).Linear ℂ :=
  u.eval_linear (holScalars σ)

lemma plottedMap_compare :
    (comparePlotted G σ).comp (naiveMap u K) =
      (plottedMap u σ).comp (comparePlotted F σ) :=
  u.eval_nat (compareSpaces σ)

lemma plottedMap_base :
    (plottedBase G σ τ f h).comp (plottedMap u σ) =
      ((plottedMap u τ).whisker (SFT.baseChangeFunctor (Sp.map f)).op).comp
        (plottedBase F σ τ f h) :=
  u.eval_nat (holSpacesBase σ τ f h)

end

/-! ### The de Rham presheaves -/

/-- Holomorphic de Rham cochains (hypercohomology). -/
abbrev Hol := plotted DiffSpace.derived σ

abbrev HolΓ := plotted DiffSpace.sections σ

abbrev NtoHol : Cx.NatX (N K) (Hol σ) := comparePlotted DiffSpace.derived σ

abbrev HolBase (h : τ.comp f = σ) := plottedBase DiffSpace.derived σ τ f h

lemma NtoHol_semi : (NtoHol σ).Semilinear σ := comparePlotted_semi _ _

lemma Hol_eq :
    Hol σ = (SFT.anPlotFunctor (Sp.pt σ)).op ⋙ PlotCat.holDR := rfl

lemma Hol_scalar :
    (inferInstance : Cx.ScalarF ℂ (Hol σ)) =
      (inferInstance : Cx.ScalarF ℂ ((SFT.anPlotFunctor (Sp.pt σ)).op ⋙ PlotCat.holDR)) := rfl

lemma HolBase_eq :
    HolBase σ τ f h =
      .ofNatTrans (Functor.whiskerRight (NatTrans.op (SFT.anPlotBC _ (hol_pt_comp h)))
        PlotCat.holDR) := rfl

lemma NtoHol_base :
    (HolBase σ τ f h).comp (NtoHol σ) =
      ((NtoHol τ).whisker (SFT.baseChangeFunctor (Sp.map f)).op).comp (Nbase f) :=
  comparePlotted_base ..

end Geo
end OAI.NumberTheory.Transcendence
