module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmp
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDerived
public import OAI.NumberTheory.Transcendence.Geo.Analytic.ZigBridge
public import OAI.NumberTheory.Transcendence.Geo.Betti.CellZig
import OAI.NumberTheory.Transcendence.Geo.Betti.CellIntegrator

/-!
# Comparing integration with sheaf cohomology

* `Analytic.PlotCat.integration k`, a natural cochain map from smooth forms to smooth singular
  cochains on plot spaces; and `viaIntegration F` given `F` with values in plot spaces.
* `Analytic.PlotCat.smoothBridge`. Assumes assembly node `Analytic.SmoothResolution`:
  smooth forms are a soft resolution of the constants on metrizable complex manifolds. Uses the
  `Betti.Test.Integrator` criterion: even just the global integration cochain map suffices
  for comparison to sheaf cohomology, by checking a germ vanishing condition.
* Comparison on cells with `Cell.Zig`; and on single manifolds.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace OAI.NumberTheory.Transcendence

open Betti
open Cx (NatX ZigBridgeOn)

namespace Analytic

attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg

namespace PlotCat

variable (k : Reg)

/-- Integration as a natural transformation. -/
def integration :
    NatX (forms k) ((smoothTest k).op ⋙ Test.cochains ℂ) where
  app X := Form.integration X.unop
  naturality f := (Form.integration_pull f.unop.toContinuousMap
    (fun x => (f.unop.regAt x).smoothAt)).symm

lemma integration_app (X : (PlotCat.{0} k)ᵒᵖ) :
    (integration k).app X = Form.integration X.unop := rfl

end PlotCat

variable {k : Reg} {C : Type*} [Category* C] (F : C ⥤ PlotCat.{0} k)

/-- Smooth de Rham cochains in a diagram. -/
abbrev formsVia := F.op ⋙ PlotCat.forms k

/-- Integration in a diagram. -/
abbrev viaIntegration : NatX (formsVia F) (smoothVia F ℂ) :=
  (PlotCat.integration k).whisker F.op

lemma viaIntegration_app (x : Cᵒᵖ) :
    (viaIntegration F).app x = Form.integration (F.obj x.unop) := rfl

attribute [local instance] Cx.ScalarF.comp'

lemma viaIntegration_linear : (viaIntegration F).Linear ℂ :=
  fun x => Form.integration_linear (F.obj x.unop)

/-- Smooth forms resolve the constants. -/
class SmoothResolution : Prop where
  soft (X : Type) [TopologicalSpace X] [Plots X] [CManifold X] [MetrizableSpace X] :
    (Form.sh X).cx.Soft
  stalk (X : Type) [TopologicalSpace X] [Plots X] [CManifold X] [MetrizableSpace X] :
    (Form.shConst X).single.Qiso

namespace Form

variable {X : Type} [TopologicalSpace X] [Plots X]

lemma integration_const :
    (integration X).comp (constCx X) = SS.augMap ℂ (smoothSing X) := by
  refine Cx.single.desc_ext (fun a => ?_)
  rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply, constCx_mk, integration_f,
    map_smul, val_one, integralCochain_const, SS.augMap_apply]

lemma integration_germ_zero {x : X} {i} (α : (cx X).E i)
    (h : (topGerm x).f i α = 0) :
    ((smoothTest X).germ x).f i ((integration X).f i α) = 0 := by
  have hx : x ∈ (⊤ : Opens X) := trivial
  have hz : germ hx (val α) = 0 := by
    rw [← raw_top, ← topGerm_val, h]
    rfl
  obtain ⟨U,hu,l,e⟩ := (germ_eq_zero hx).mp hz
  exact Test.germ_zero.mpr ⟨U, hu,
    res_integralCochain_zero (X := X) i (α := val α) (U := U)
      ((restr_eq_restr l l).mp (by rw [e, map_zero]))⟩

lemma globalIntegrator_germ (x : X) (i : ℤ) (s : (sh X).cx.globalCx.E i)
    (h : ((sh X).cx.gEval x).f i s = 0) :
    ((smoothTest X).germ x).f i (((integration X).comp (ofGlobal X)).f i s) = 0 :=
  integration_germ_zero ((ofGlobal X).f i s) (by
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_f, topGerm_ofGlobal, h])

lemma globalIntegrator_aug :
    (((integration X).comp (ofGlobal X)).comp (shConst X).single.onGlobal).comp
      (Betti.coeffSection _ _) = SS.augMap ℂ (smoothSing X) := by
  rw [Cx.Hom.comp_assoc, global_const, Cx.Hom.comp_assoc,
    ← Cx.Hom.comp_assoc (ofGlobal X), ofGlobal_toGlobal, Cx.Hom.id_comp, integration_const]

end Form

namespace SmoothResolution

variable [SmoothResolution] (X : Type) [TopologicalSpace X] [Plots X]
  [CManifold X] [MetrizableSpace X]

lemma into_qiso : (Form.into X).Qiso :=
  letI := metrizableSpaceMetric X
  ((soft X).qiso_intoRsections ⟨0, fun x =>
    (Form.stalk x).isGE_zero Form.stalk_nonneg⟩).comp Form.toGlobal_qiso

lemma augment_qiso : (Form.augment X).Qiso := (stalk X).rg

end SmoothResolution

namespace PlotCat

/-- Full-subcategory predicate used in smooth comparison. -/
def drGood (k : Reg) : ObjectProperty (PlotCat.{0} k) :=
  fun X => CManifold X ∧ MetrizableSpace X

lemma drGood.test {X : PlotCat.{0} k} (h : drGood k X) :
    ((smoothTest k).obj X).Good := by
  obtain ⟨_,_⟩ := h
  exact smoothTest_good X

variable [SmoothResolution]

private lemma integrator (hg : ∀ j, drGood k (F.obj j)) :
    Test.Integrator (F := F ⋙ smoothTest k) (R := ℂ)
      (A := (smoothCoeffs k).pre F)
      ((smoothConst k).single.pre F)
      (((integration k).comp (formsOfGlobal k)).whisker F.op) where
  good j := (hg j).test
  soft j := by
    obtain ⟨_,_⟩ := hg j
    exact SmoothResolution.soft (F.obj j)
  germ_zero j := Form.globalIntegrator_germ (X := F.obj j)
  aug j := Form.globalIntegrator_aug (X := F.obj j)

abbrev smoothToMiddle (k : Reg) :=
  (Test.toMiddle ℂ).whisker (smoothTest k).op

abbrev smoothConstToMiddle (k : Reg) :
    NatX (bettiCx k) ((smoothTest k).op ⋙ Test.middle ℂ) :=
  (Test.constToMiddle ℂ).whisker (smoothTest k).op

private lemma bridge_exists (hg : ∀ j, drGood k (F.obj j)) :
    ∃ g : NatX (F.op ⋙ smoothDerived k)
        (F.op ⋙ (smoothTest k).op ⋙ Test.middle ℂ),
      g.comp ((smoothInto k).whisker F.op) =
        ((smoothToMiddle k).comp (integration k)).whisker F.op ∧
      g.comp ((smoothAugment k).whisker F.op) = (smoothConstToMiddle k).whisker F.op := by
  have h := integrator F hg
  refine ⟨h.bridge, ?_, ?_⟩
  · refine (congrArg (fun t => t.comp ((formsToGlobal k).whisker F.op)) h.left).trans ?_
    exact congrArg
      (fun u => (((smoothToMiddle k).comp (integration k)).comp u).whisker F.op)
      (formsOfGlobal_toGlobal k)
  · exact h.right

/-- Comparison bridge. The two routes, first via smooth sheaf cohomology,
second via smooth singular cochains, to Godement hypercohomology of the
smooth singular sheaf cochains, agree. -/
theorem smoothBridge (k : Reg) :
    ZigBridgeOn (drGood k) (smoothInto k) (smoothAugment k)
      (smoothToMiddle k) (smoothConstToMiddle k) (integration k) where
  qa x h := by
    obtain ⟨_,_⟩ := h
    exact SmoothResolution.into_qiso x
  qb x h := by
    obtain ⟨_,_⟩ := h
    exact SmoothResolution.augment_qiso x
  qc _ h := h.test.qiso_toMiddle
  qd _ h := h.test.qiso_constToMiddle
  bridge := bridge_exists (drGood k).ι (fun x => x.property)

end PlotCat

open PlotCat

private lemma eq_of_match {U : Type*} {V : Type*} {f : U → V} (hf : Function.Injective f)
    {u v : U} {w : V} (h : f v = w) : f u = w ↔ u = v :=
  h ▸ hf.eq_iff

variable [SmoothResolution] (A : Cell C)

/-- On cells: for Betti zigzag-related classes, matching a smooth-form class
in Godement cohomology ↔ matching it by integration on smooth simplices. -/
lemma integration_zig (hg : ∀ j, drGood k (F.obj (A.X j)))
    {i} {x : A.HS (F ⋙ forgetTop k) ℂ i} {y : A.HSh (F ⋙ forgetTop k) ℂ i}
    (h : Cell.Zig x y) (z : (A.coh (formsVia F)).H i) :
    (A.cohNat ((smoothInto k).whisker F.op)).H i z =
      (A.cohNat ((smoothAugment k).whisker F.op)).H i y ↔
    (A.cohNat (viaIntegration F)).H i z =
      (A.cohNat (viaRestrictSmooth F ℂ)).H i x := by
  have b := (smoothBridge k).cell A F hg
  refine (b.agrees z y).trans ?_
  have e := Test.zig_incl (F := F ⋙ PlotCat.smoothTest k) (R := ℂ) (x := x) (y := y) h
  exact eq_of_match (b.qc i).1 e

omit [SmoothResolution] in
lemma match_incl (X : Test) {R : Type} [AddCommGroup R]
    {i} {x : cohom R X i} {y : sheafCohom R X i} (h : ClassZig x y) :
    ((Test.toMiddle R).app (op X)).H i ((Test.pull R X.incl).H i x) =
      ((Test.constToMiddle R).app (op X)).H i y := by
  have hid : Cx.Hom.H ((Test.sheafTheory R).map X.incl.op) i y = y := by
    have e : (Test.sheafTheory R).map X.incl.op = Cx.Hom.id _ :=
      (Betti.sheafTheory R).map_id (op (TopCat.of X))
    rw [e, Cx.Hom.id_H]
    rfl
  exact (sqH ((Test.toMiddle R).naturality X.incl.op) x).symm.trans
    ((congrArg _ h).trans ((sqH ((Test.constToMiddle R).naturality X.incl.op) y).trans
      (congrArg _ hid)))

namespace Form

variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [MetrizableSpace X]

lemma integration_classZig {i} {x : cohom ℂ X i} {y : sheafCohom ℂ X i}
    (h : ClassZig x y) (z : (cx X).H i) :
    (into X).H i z = (augment X).H i y ↔
      (Form.integration X).H i z = (restrictSmooth ℂ X).H i x := by
  have b := (smoothBridge .smooth).app (x := PlotCat.of .smooth X)
    ⟨‹CManifold X›, ‹MetrizableSpace X›⟩
  exact (b.agrees z y).trans (eq_of_match (b.qc i).1
    (match_incl (Betti.smoothTest X) (x := x) (y := y) h))

lemma eq_drIso_via [DrCmp] {i} {x : cohom ℂ X i} {y : sheafCohom ℂ X i}
    (h : ClassZig x y) (z : (cx X).H i) :
    x = drIso X i z ↔ (into X).H i z = (augment X).H i y := by
  rw [integration_classZig h, eq_drIso_iff, eq_comm]

lemma integration_qiso : (Form.integration X).Qiso :=
  ((smoothBridge .smooth).app (x := PlotCat.of .smooth X)
    ⟨‹CManifold X›, ‹MetrizableSpace X›⟩).qiso

end Form

/-! ### Cup products -/

namespace PlotCat

abbrev smoothSingCx (k : Reg) :=
  (smoothTest k).op ⋙ Test.cochains ℂ
abbrev smoothMiddle (k : Reg) :=
  (smoothTest k).op ⋙ Test.middle ℂ

def smoothSingCup (k : Reg) :
    Cx.PairingF (smoothSingCx k) (smoothSingCx k) (smoothSingCx k) where
  app X := smoothCup X.unop
  naturality f := smoothPull_cup f.unop.toContinuousMap (fun x => (f.unop.regAt x).smoothAt)

end PlotCat

theorem DrCmp.of_cups
    (pS : Cx.PairingF (smoothDerived .smooth) (smoothDerived .smooth) (smoothDerived .smooth))
    (pB : Cx.PairingF (bettiCx .smooth) (bettiCx .smooth) (bettiCx .smooth))
    (pM : Cx.PairingF (smoothMiddle .smooth) (smoothMiddle .smooth) (smoothMiddle .smooth))
    (ha : (formsCup .smooth).Maps pS (smoothInto _) (smoothInto _) (smoothInto _))
    (hb : pB.Maps pS (smoothAugment _) (smoothAugment _) (smoothAugment _))
    (hc : (smoothSingCup .smooth).Maps pM
      (smoothToMiddle _) (smoothToMiddle _) (smoothToMiddle _))
    (hd : pB.Maps pM
      (smoothConstToMiddle _) (smoothConstToMiddle _) (smoothConstToMiddle _)) :
    DrCmp where
  qiso _ := Form.integration_qiso
  maps_cup {X} _ _ hx mx _ _ _ h x y :=
    (smoothBridge _).app_pairing (x := PlotCat.of .smooth X) ha hb hc hd ⟨hx,mx⟩ h x y
  maps_relCup {X D} _ _ hx mx _ _ hd' md f hf _ _ _ h x y :=
    (smoothBridge _).rel_pairing ha hb hc hd
      (⟨f,hf⟩ : PlotCat.of .smooth D ⟶ PlotCat.of .smooth X)
      ⟨hd',md⟩ ⟨hx,mx⟩ h x y

end Analytic
end OAI.NumberTheory.Transcendence
