module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.HD
public import OAI.NumberTheory.Transcendence.Geo.Log.Constants
public import OAI.NumberTheory.Transcendence.Lefschetz.HB

/-!
# Period map

For a cell X over K and complex place s, `X.period s i` from
algebraic de Rham cohomology `HD` to Betti cohomology `HB` is induced
by the zigzag

    dR → holExt ← anGod → middle ← singular cochains

where

* `holExt` is the same descent construction as `dR`, starting instead from
  holomorphic de Rham cochains (`Hol`);
* `anGod` denotes Godement cochains for the constant sheaf of complex numbers
  on complex point spaces;
* `middle` denotes Godement cochains for the complex of sheaves of singular cochains.

The first map is the canonical one from algebraic to holomorphic forms; the
second and third maps come from the canonical maps from constants to
holomorphic forms and singular cochains.

`X.PeriodRel` spells out the resulting relation between cohomologies.
We bundle as a semilinear map with fallback zero pending proofs.
This file only gives definitions and basic cochain-level compatibilities.
Also includes `Cell.unitD`.

If defeq of `holExt` to the raw `Deligne.extend` is needed:

    open OAI.NumberTheory.Transcendence Geo
    attribute [local semireducible]
      holExt holExtScalar holRealize holUnit holExtBase
    attribute [local implicit_reducible] holExt holExtScalar

-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Analytic

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar
  Geo.compareMap
  Geo.toHol Geo.Nunit
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
attribute [local instance] Cx.ScalarF.comp'
attribute [local implicit_reducible] SFT.baseChangeFunctor

variable {K L : Type} [Field K] [Field L]
variable (s : K →+* ℂ) (t : L →+* ℂ) (σ : K →+* L)

namespace Geo
open Deligne

section

attribute [local implicit_reducible] SnPair.openF SnPair.baseChangeFunctor
attribute [local irreducible] extend extendMap fullUnit extendOver
attribute [local semireducible] dR dRScalar dRunit dRbase
attribute [local implicit_reducible] dR dRScalar

/-- The holomorphic analogue of `dR`. -/
def holExt : (SchFT K)ᵒᵖ ⥤ Cx.{1} :=
  extend (restrictBasis (Hol s))

attribute [local implicit_reducible] holExt

@[implicit_reducible]
def holExtScalar : Cx.ScalarF ℂ (holExt s) :=
  inferInstanceAs (Cx.ScalarF ℂ (extend (restrictBasis (Hol s))))

instance : Cx.ScalarF ℂ (holExt s) := holExtScalar s


def holUnit : Cx.NatX (Hol s) (holExt s) :=
  fullUnit (Hol s)

lemma holUnit_linear : (holUnit s).Linear ℂ :=
  fullUnit_linear _

def holRealize : Cx.NatX (dR K) (holExt s) :=
  extendMap (restrictMap (NtoHol s))

lemma holRealize_semi : (holRealize s).Semilinear s :=
  extendMap_semilinear (a := restrictMap (NtoHol s)) fun _ => NtoHol_semi s _

lemma holRealize_unit :
    (holRealize s).comp (dRunit K) = (holUnit s).comp (NtoHol s) :=
  fullUnit_naturality _

def holExtBase (h : t.comp σ = s) :
    Cx.NatX (holExt s) ((SFT.baseChangeFunctor (Sp.map σ)).op ⋙ holExt t) :=
  extendOver σ (restrictOver (HolBase s t σ h))

variable (h : t.comp σ = s)

lemma holExtBase_semi : (holExtBase s t σ h).Semilinear (RingHom.id ℂ) :=
  extendOver_semilinear (a := restrictOver (HolBase s t σ h))
    (η := RingHom.id ℂ) fun _ => plottedBase_linear _ s t σ h _

lemma holExtBase_linear : (holExtBase s t σ h).Linear ℂ :=
  holExtBase_semi s t σ h

lemma holUnit_base :
    (holExtBase s t σ h).comp (holUnit s) =
      ((holUnit t).whisker _).comp (HolBase s t σ h) :=
  extendOver_fullUnit _

lemma holRealize_base :
    (holExtBase s t σ h).comp (holRealize s) =
      ((holRealize t).whisker _).comp (dRbase σ) :=
  Cx.NatX.ext fun X =>
    (extendOver_square (restrictOver (Nbase σ)) (restrictOver (HolBase s t σ h))
      (restrictMap (NtoHol s)) (restrictMap (NtoHol t))
      (fun W => congrArg (fun a => Cx.NatX.app a (op W.U)) (NtoHol_base s t σ h).symm)
      X.unop).symm

end

attribute [irreducible] holExt holExtScalar holUnit holRealize holExtBase

/-- Godement cochains for constant coefficients on complex point spaces. -/
abbrev anGod (A : Type) [AddCommGroup A] :=
  (SFT.anFunctor (Sp.pt s)).op ⋙ Betti.sheafTheory A

def holVia : Cx.NatX (anGod s ℂ) (holExt s) :=
  (holUnit s).comp (toHol s)

lemma holVia_linear : (holVia s).Linear ℂ :=
  fun X => (holUnit_linear s X).comp (toHol_linear s X)

lemma holVia_base (h : t.comp σ = s) (X : SchFT K) :
    ((holExtBase s t σ h).app (op X)).comp ((holVia s).app (op X)) =
      ((holVia t).app (op (X.baseChange (Sp.map σ)))).comp
        ((Betti.sheafTheory ℂ).map ((SFT.anBC _ (hol_pt_comp h)).app X).op) := by
  have e := congrArg (fun a => Cx.NatX.app a (op X)) (holUnit_base s t σ h)
  simp only [holVia, Cx.NatX.comp_app] at *
  rewrite [← Cx.Hom.comp_assoc, e, Cx.Hom.comp_assoc, toHol_base]
  exact (Cx.Hom.comp_assoc _ _ _).symm

/-! ### Constants -/

def dRconst (X : SchFT K) : Cx.single 0 K ⟶ₖ (dR K).obj (op X) :=
  ((dRunit K).app (op X)).comp (Nunit X)

lemma dRconst_linear (X : SchFT K) : (dRconst X).Linear K :=
  (dRunit_linear (op X)).comp (Nunit_linear X)

lemma dRconst_naturality {X Y : SchFT K} (f : X ⟶ Y) :
    ((dR K).map f.op).comp (dRconst Y) = dRconst X := by
  rw [dRconst, dRconst, ← Cx.Hom.comp_assoc, (dRunit K).naturality, Cx.Hom.comp_assoc,
    Nunit_naturality]

lemma dRconst_base (X : SchFT K) :
    ((dRbase σ).app (op X)).comp (dRconst X) =
      (dRconst (X.baseChange (Sp.map σ))).comp (Cx.single.map 0 σ.toAddMonoidHom) := by
  have e := congrArg (fun a => Cx.NatX.app a (op X)) (dRunit_base σ)
  simp only [Cx.NatX.comp_app, Cx.NatX.whisker_app] at e
  unfold dRconst
  rewrite [← Cx.Hom.comp_assoc, e, Cx.Hom.comp_assoc, Nbase_unit]
  exact (Cx.Hom.comp_assoc _ _ _).symm


lemma holRealize_const (X : SchFT K) :
    ((holRealize s).app (op X)).comp (dRconst X) =
      ((holVia s).app (op X)).comp
        ((Betti.coeffUnit _ _).comp (Cx.single.map 0 s.toAddMonoidHom)) := by
  have e := congrArg (fun a => Cx.NatX.app a (op X)) (holRealize_unit s)
  simp only [Cx.NatX.comp_app] at e
  rewrite [dRconst, ← Cx.Hom.comp_assoc, e, Cx.Hom.comp_assoc, NtoHol_unit, holVia,
    Cx.NatX.comp_app]
  exact (Cx.Hom.comp_assoc _ _ _).symm

end Geo

namespace Cell
open Geo


def constD (X : SchFT K) : K →ₗ[K] (single X).HD 0 :=
  let e : (Cx.single 0 K).H 0 ≃ₗ[K] K :=
    { Cx.single.HEquiv 0 K with map_smul' := fun _ _ => Cx.single.HEquiv_smul .. }
  (singleD 0 X).symm.toLinearMap ∘ₗ
    (dRconst X).HLinear (dRconst_linear X) 0 ∘ₗ e.symm.toLinearMap

lemma constD_apply (X : SchFT K) (x) :
    constD X x = (singleD 0 X).symm ((dRconst X).H 0 ((Cx.single.HEquiv 0 K).symm x)) :=
  rfl

lemma singleD_constD (X : SchFT K) (x) :
    singleD 0 X (constD X x) = (dRconst X).H 0 ((Cx.single.HEquiv 0 K).symm x) := by
  rw [constD_apply, LinearEquiv.apply_symm_apply]

lemma pullD_constD {X Y : SchFT K} (f : X ⟶ Y) (x : K) :
    pullD 0 (singleMap f) (constD Y x) = constD X x := by
  apply (singleD 0 X).injective
  rw [singleD_pullD, singleD_constD, singleD_constD, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    dRconst_naturality]

variable (K) in
/-- The unit. -/
abbrev unitD : K →ₗ[K] (single (SFT.base (Sp K))).HD 0 :=
  constD _


lemma Along.pullD_constD {X : SchFT L} {Y : SchFT K}
    (g : X.X ⟶ Y.X) (hg : g ≫ Y.π = X.π ≫ Sp.map σ) (x : K) :
    (Along.single (Sp.map σ) g hg).pullD 0 (constD Y x) = constD X (σ x) := by
  apply (singleD 0 X).injective
  rewrite [Along.singleD_pullD, singleD_constD, singleD_constD, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, Along.pullObj, Cx.Hom.comp_assoc, dRconst_base, ← Cx.Hom.comp_assoc,
    dRconst_naturality, Cx.Hom.comp_H, AddMonoidHom.comp_apply, Cx.single.HEquiv_symm_apply,
    Cx.Hom.H_cl _ (Cx.single.cycle _)]
  rfl


/-! ### The period map -/

/-- Canonical relation defining the period map. -/
def PeriodRel (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ)
    (x : X.HD i) (y : X.HB (Sp.pt s) ℂ i) : Prop :=
  ∃ z : (X.coh (anGod s ℂ)).H i,
    (X.cohNat (holRealize s)).H i x = (X.cohNat (holVia s)).H i z ∧
    (X.cohNat ((Betti.toMiddle ℂ).whisker (SFT.anFunctor (Sp.pt s)).op)).H i y =
      (X.cohNat ((Betti.constToMiddle ℂ).whisker (SFT.anFunctor (Sp.pt s)).op)).H i z

open Classical in
/-- The period map. -/
def period (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ) :
    X.HD i →ₛₗ[s] X.HB (Sp.pt s) ℂ i :=
  if h : ∃ f : X.HD i →ₛₗ[s] X.HB (Sp.pt s) ℂ i, ∀ x y, f x = y ↔ X.PeriodRel s i x y
    then h.choose else 0

lemma period_eq_of_rel (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ)
    (f : X.HD i →ₛₗ[s] X.HB (Sp.pt s) ℂ i) (hf : ∀ x y, f x = y ↔ X.PeriodRel s i x y) :
    X.period s i = f := by
  unfold period; split
  next h =>
    ext x
    exact (h.choose_spec x _).mpr ((hf x _).mp rfl)
  next h => exact (h ⟨f, hf⟩).elim

attribute [irreducible] period

end Cell
end OAI.NumberTheory.Transcendence
