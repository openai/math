module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.SmoothBridge
public import OAI.NumberTheory.Transcendence.Geo.Analytic.HolToSmooth
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XPairForm
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmpProof
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Geo.SA.Topology

/-! # Algebraic periods by integration

* `Geo.toForm`: global algebraic differential forms as smooth forms
  on complex point spaces (canonical map via holomorphic forms).
  Unbundled as `Geo.asForm` to `Analytic.Form`.
* `Cell.viaRestrictSmooth_period_fromForms`: the period of an algebraic
  differential form computed by integration on smooth simplices.
  Holds for any smooth cell. Also single schemes and pairs.

Germs of `asForm`: `Geo.raw_asForm`, `stalkForm`, `holizeOs`, `holizeStalk`.
Dlog computed in `Geo.asForm_dlog`.

For performance and defeq: if hiding definitions like `DiffSpace.sections`,
hide also `Geo.toForm` (`attribute [local irreducible]`), lest unfolding
under such local attributes trigger projection errors.

See also `Geo.Analytic.Integration` on extracting pairings with paths.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Analytic
open Cx (NatX)
open TopologicalSpace (Opens MetrizableSpace)

lemma Geo.smoothAtAn {S : Scheme.{0}} (s : S.pt ℂ)
    {X Y : SFT S} (f : X ⟶ Y) (x) :
    SmoothAt (f.an s) x :=
  (((SFT.anPlotFunctor s).map f).regAt x).smoothAt

attribute [local instance] Cx.ScalarF.comp'
attribute [local irreducible]
  DiffSpace.derived
  CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  Cell.coh Cell.cohNat Cell.betSh

namespace Geo

open PlotCat

variable {K : Type} [CommRing K] (σ : K →+* ℂ)

section

attribute [local irreducible]
  DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar

/-- Analytification of algebraic differential forms, as smooth forms. -/
def toForm :
    NatX (NΓ K) (formsVia (SFT.anPlotFunctor (Sp.pt σ))) :=
  (holToForms.whisker (SFT.anPlotFunctor (Sp.pt σ)).op).comp
    (comparePlotted DiffSpace.sections σ)

lemma toForm_semi : (toForm σ).Semilinear σ :=
  fun x => (holToForms_linear _).semi.comp (comparePlotted_semi _ _ x)

variable {X Y : SchFT K} {i j : ℤ}

abbrev toFormAt (σ : K →+* ℂ) (X : SchFT K) :
    (NΓ K).obj (op X) ⟶ₖ Form.cx (X.pt (Sp.pt σ)) :=
  (toForm σ).app (op X)

lemma toFormAt_pull (f : X ⟶ Y) :
    (Form.pullGlobalCx (f.an (Sp.pt σ)) (smoothAtAn _ f)).comp (toFormAt σ Y) =
      (toFormAt σ X).comp ((NΓ K).map f.op) :=
  (toForm σ).naturality f.op

/-- Read an algebraic differential form as a smooth form. -/
def asForm : ((NΓ K).obj (op X)).E i →ₛₗ[σ] Form (X.pt (Sp.pt σ)) :=
  Form.val.comp ((toFormAt σ X).fSemilinear (toForm_semi σ _) i)

lemma asForm_eq (a : ((NΓ K).obj (op X)).E i) :
    asForm σ a = Form.val ((toFormAt σ X).f i a) := rfl

lemma asForm_deg (a : ((NΓ K).obj (op X)).E i) : (asForm σ a).HasDeg i :=
  Form.hasDeg_val _

lemma asForm_d (h : i+1=j) (a : ((NΓ K).obj (op X)).E i) :
    asForm σ (((NΓ K).obj (op X)).d h a) = Form.d (asForm σ a) := by
  rw [asForm_eq, ← Cx.Hom.comm, Form.val_d, asForm_eq]

lemma asForm_closed {a : ((NΓ K).obj (op X)).E i} (ha : ((NΓ K).obj (op X)).Cycle a) :
    Form.d (asForm σ a) = 0 := by
  rw [← asForm_d σ rfl, ha, map_zero]

lemma pull_asForm (f : X ⟶ Y) (a : ((NΓ K).obj (op Y)).E i) :
    Form.pullGlobal (f.an (Sp.pt σ)) (smoothAtAn _ f) (asForm σ a) =
      asForm σ (((NΓ K).map f.op).f i a) :=
  congrArg (fun h => Form.val (Cx.Hom.f h i a)) (toFormAt_pull σ f)

end

lemma toFormAt_eq {X : SchFT K} :
    toFormAt σ X = (Form.globalOfHol _).comp
      ((comparePlotted DiffSpace.sections σ).app (op X)) := rfl

end Geo

/-! ## Comparison -/

attribute [local irreducible] Cx.Hom.H

namespace Cell
open Geo PlotCat Betti

variable {K : Type} [Field K] (X : Cell (SchFT K)) (σ : K →+* ℂ)

lemma drGood_an {Y : SchFT K} [Smooth Y.π] :
    drGood .hol ((SFT.anPlotFunctor (Sp.pt σ)).obj Y) :=
  show CManifold (Y.pt (Sp.pt σ)) ∧ MetrizableSpace (Y.pt (Sp.pt σ)) from
  ⟨inferInstance, SASpace.metrizable Set.univ _⟩

private def cmpDerived :
    NatX (Hol σ) ((SFT.anPlotFunctor (Sp.pt σ)).op ⋙ smoothDerived .hol) :=
  holToDerived.whisker (SFT.anPlotFunctor (Sp.pt σ)).op

private lemma comp_into :
    ((smoothInto .hol).whisker (SFT.anPlotFunctor (Sp.pt σ)).op).comp (toForm σ) =
      (cmpDerived σ).comp ((NtoHol σ).comp (Ninto K)) := by
  rw [plottedMap_compare]
  exact congrArg (fun f => (f.whisker (SFT.anPlotFunctor (Sp.pt σ)).op).comp
    (comparePlotted DiffSpace.sections σ)) holToDerived_into.symm

private lemma comp_augment :
    (cmpDerived σ).comp (toHol σ) =
      (smoothAugment .hol).whisker (SFT.anPlotFunctor (Sp.pt σ)).op :=
  congrArg (fun f => f.whisker (SFT.anPlotFunctor (Sp.pt σ)).op) holToDerived_augment

attribute [local irreducible]
  DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar

attribute [local irreducible] Geo.toForm

variable [Geo.Comparison]

/-- Algebraic de Rham period computed on smooth simplices. -/
theorem viaRestrictSmooth_period_fromForms (hs : ∀ j, Smooth (X.X j).π)
    {i} (x : (X.coh (NΓ K)).H i) :
    (X.cohNat (viaRestrictSmooth (SFT.anPlotFunctor (Sp.pt σ)) ℂ)).H i
      (X.period σ i (X.fromForms i x)) =
    (X.cohNat ((viaIntegration (SFT.anPlotFunctor (Sp.pt σ))).comp (toForm σ))).H i x := by
  let := SmoothResolution.assemblyStep
  obtain ⟨z,-,hz⟩ := X.period_rel σ i (X.fromForms i x)
  have h := (X.period_fromN_eq_iff σ i hs _ hz).mp (congrArg _ (X.fromForms_eq x).symm)
  rw [cohNat_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  refine ((integration_zig _ X (fun _ => drGood_an σ) hz _).mp ?_).symm
  rw [X.cohNat_H_square (comp_into σ), cohNat_comp, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply, h, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← cohNat_comp, comp_augment]
  rfl

/-! ### Single schemes and pairs -/

variable {A B : SchFT K} {i : ℤ}

/-- Period by integration for a closed algebraic form. -/
theorem restrictSmooth_period_formsD [Smooth A.π]
    {a : ((NΓ K).obj (op A)).E i} (ha : ((NΓ K).obj (op A)).Cycle a) :
    (restrictSmooth ℂ (A.pt (Sp.pt σ))).H i (singleB (Sp.pt σ) ℂ i A
      ((single A).period σ i (A.formsD i (((NΓ K).obj (op A)).cl a)))) =
    Form.integralClass i (asForm σ a) := by
  have e := congrArg
    ((cohSingleIso (smoothVia (SFT.anPlotFunctor (Sp.pt σ)) ℂ) A).hom.H i)
    ((single A).viaRestrictSmooth_period_fromForms σ (fun _ => ‹Smooth A.π›)
      ((cohSingleIso (NΓ K) A).inv.H i (((NΓ K).obj (op A)).cl a)))
  erw [← SFT.formsD_eq, Cx.square_H_apply (cohSingleIso_nat _ _ _),
    Cx.square_H_apply (cohSingleIso_nat _ _ _), Cx.iso_inv_hom_H_apply,
    Cx.Hom.H_cl _ ha] at e
  exact e

variable {f : B ⟶ A} {a : ((NΓ K).obj (op A)).E i}
  {b : ((NΓ K).obj (op B)).E (i-1)}

omit [Geo.Comparison] in
lemma PairFormCycle.pull_asForm (h : PairFormCycle f a b) :
    Form.pullGlobal (f.an (Sp.pt σ)) (smoothAtAn _ f) (asForm σ a) =
      Form.d (asForm σ b) := by
  rw [Geo.pull_asForm, h.2, asForm_d]

/-- Period by integration for a relative cocycle in global algebraic forms. -/
theorem relRestrictSmooth_period_pairForm [Smooth A.π] [Smooth B.π]
    (h : PairFormCycle f a b) :
    (relRestrictSmooth ℂ (f.an (Sp.pt σ)) (smoothAtAn _ f)).H i (pairB (Sp.pt σ) ℂ i f
      ((pair f).period σ i (pairForm f i a b))) =
    Form.relIntegralClass (f.an (Sp.pt σ)) (smoothAtAn _ f) i (asForm σ a) (asForm σ b) := by
  have hs : ∀ j, Smooth ((pair f).X j).π := by
    rintro (_ | _)
    · exact ‹Smooth B.π›
    · exact ‹Smooth A.π›
  have e := congrArg
    ((cohPairIso (smoothVia (SFT.anPlotFunctor (Sp.pt σ)) ℂ) f).hom.H i)
    ((pair f).viaRestrictSmooth_period_fromForms σ hs
      ((cohPairIso (NΓ K) f).inv.H i
        ((Cx.fiber ((NΓ K).map f.op)).cl (Cx.fiber.mk a b))))
  erw [Cx.square_H_apply (cohPairIso_nat _ _ _), Cx.square_H_apply (cohPairIso_nat _ _ _),
    Cx.iso_inv_hom_H_apply, Cx.Hom.H_cl (Cx.fiber.map _ _ _) h.cycle_mk] at e
  exact e

end Cell

/-! ## Germ computations -/

namespace Geo

variable {K : Type} [CommRing K] (σ : K →+* ℂ) {X : SchFT K}

lemma holizeAllows :
    X.dlogDiff.Allows (holDiff (X.pt (Sp.pt σ)))
      (PrelogSh.unitsMap (X.π.anHolMap (Sp.pt σ))) :=
  (compareMap (Sp.pt σ) X).allows

abbrev algDiffStalk (p : X.X) := X.dlogDiff.stalk p

def holizeStalk (x : X.pt (Sp.pt σ)) :
    (algDiffStalk x.1.support).cdga.Hom (holDiffStalk x).cdga :=
  (holizeAllows σ x).map

def stalkForm (x : X.pt (Sp.pt σ)) :
    (algDiffStalk x.1.support).cdga.Hom (Form.stalk x) :=
  (Form.ofHol x).comp (holizeStalk σ x)

/-- The function-germ map. -/
def holizeOs (x : X.pt (Sp.pt σ)) :
    X.X.Os x.1.support →+* HolOs x :=
  (X.π.anHolMap (Sp.pt σ)).stalk x

/-- Read a global algebraic form in the stalk. -/
def algFormGerm {i} (a : ((NΓ K).obj (op X)).E i) (p : X.X) :
    (algDiffStalk p).cdga :=
  (a.app p ()).val

lemma raw_asForm {i} (a : ((NΓ K).obj (op X)).E i) (x : X.pt (Sp.pt σ)) :
    (asForm σ a).raw x = (stalkForm σ x).f (algFormGerm a x.1.support) := by
  exact Form.raw_globalOfHol (X := X.pt (Sp.pt σ)) (i := i)
    (((comparePlotted DiffSpace.sections σ).app (op X)).f i a) x

variable {x : X.pt (Sp.pt σ)}

lemma holizeStalk_of (u : X.X.Os x.1.support) :
    (holizeStalk σ x).f ((algDiffStalk x.1.support).of u) =
      (holDiffStalk x).of (holizeOs σ x u) :=
  (holizeAllows σ x).map_of _

lemma holizeStalk_Dx (u : X.X.Os x.1.support) :
    (holizeStalk σ x).f ((algDiffStalk x.1.support).Dx u) =
      (holDiffStalk x).Dx (holizeOs σ x u) :=
  (holizeAllows σ x).map_Dx _

lemma holizeStalk_Dlog (u : (X.X.Os x.1.support)ˣ) :
    (holizeStalk σ x).f ((algDiffStalk x.1.support).Dlog u) =
      (holDiffStalk x).Dlog (Units.map (holizeOs σ x).toMonoidHom u) :=
  (holizeAllows σ x).map_Dlog _

lemma stalkForm_apply (u) :
    (stalkForm σ x).f u = (Form.ofHol x).f ((holizeStalk σ x).f u) := rfl

variable {U : Opens (X.pt (Sp.pt σ))} {φ : X.pt (Sp.pt σ) → ℂ}

lemma stalkForm_of (hx : x ∈ U) (hf : HolOn φ U)
    {u : X.X.Os x.1.support} (hu : holizeOs σ x u = holGerm x φ) :
    (stalkForm σ x).f ((algDiffStalk x.1.support).of u) =
      Form.germ hx (Form.ofFun φ hf.smoothOn) := by
  rw [stalkForm_apply, holizeStalk_of, hu, Form.ofHol_of_holGerm hx hf]

lemma stalkForm_Dx (hx : x ∈ U) (hf : HolOn φ U)
    {u : X.X.Os x.1.support} (hu : holizeOs σ x u = holGerm x φ) :
    (stalkForm σ x).f ((algDiffStalk x.1.support).Dx u) =
      Form.germ hx (Form.d (Form.ofFun φ hf.smoothOn)) := by
  rw [stalkForm_apply, holizeStalk_Dx, hu, Form.ofHol_Dx_holGerm hx hf]

lemma stalkForm_Dlog (hx : x ∈ U) (hf : HolOn φ U) (hn : ∀ z ∈ U, φ z ≠ 0)
    {u : (X.X.Os x.1.support)ˣ} (hu : holizeOs σ x u.val = holGerm x φ) :
    (stalkForm σ x).f ((algDiffStalk x.1.support).Dlog u) =
      Form.germ hx (Form.dlog φ hf.smoothOn hn) := by
  rw [stalkForm_apply, holizeStalk_Dlog]
  exact Form.ofHol_Dlog_holGerm hx hf hn hu

lemma holizeOs_eval {f : X.X.Raw} (h : X.X.RegAt x.1.support f) :
    holizeOs σ x (f x.1.support) =
      holGerm x (fun z => z.1.eval f) :=
  X.π.anHolMap_apply h

lemma holizeOs_evalΓ (x : X.pt (Sp.pt σ)) (f : Γ(X.X, ⊤)) :
    holizeOs σ x (X.X.germOs ⊤ x.1.support trivial f) =
      holGerm x (fun z => z.1.evalΓ f) := by
  erw [← X.X.rawOf_apply, holizeOs_eval σ (X.X.regOn_rawOf ⊤ f _ trivial)]
  simp only [Scheme.pt.eval_rawOf_top]

lemma holOn_evalΓ (f : Γ(X.X, ⊤)) :
    HolOn (fun x : X.pt (Sp.pt σ) => x.1.evalΓ f)
      (⊤ : Opens (X.pt (Sp.pt σ))) := by
  simp only [← Scheme.pt.eval_rawOf_top]
  exact fun _ _ => Scheme.Hom.regAt_eval (X.X.regOn_rawOf _ _ _ trivial)

lemma asForm_dlog (u : Γ(X.X, ⊤)ˣ) :
    asForm σ (X.dlog u) =
      Form.dlog (fun x => x.1.evalΓ u.val) (holOn_evalΓ σ u.val).smoothOn
        (fun x _ => (x.1.evalUnit u).ne_zero) := by
  refine Form.ext_germ fun x hx => ?_
  rw [← Form.raw_top, raw_asForm]
  refine Eq.trans ?_ (stalkForm_Dlog (u := LogSch.unitRaw X.X u _) σ hx
    (holOn_evalΓ σ u.val) _ (holizeOs_evalΓ σ x u.val))
  exact congrArg (fun a => (stalkForm σ x).f a.val) (X.dlog_eval u _)

lemma asForm_of {a : ((NΓ K).obj (op X)).E 0} {f : Γ(X.X, ⊤)}
    (h : ∀ p, algFormGerm a p = (algDiffStalk p).of (X.X.germOs ⊤ p trivial f)) :
    asForm σ a =
      Form.ofFun (fun x => x.1.evalΓ f) (holOn_evalΓ σ f).smoothOn := by
  refine Form.ext_germ fun x hx => ?_
  rw [← Form.raw_top, raw_asForm, h, stalkForm_of σ hx (holOn_evalΓ σ f) (holizeOs_evalΓ σ x f)]

lemma asForm_mul {i j k} {a : ((NΓ K).obj (op X)).E i} {b : ((NΓ K).obj (op X)).E j}
    {c : ((NΓ K).obj (op X)).E k}
    (h : ∀ p, algFormGerm c p = algFormGerm a p * algFormGerm b p) :
    asForm σ c = asForm σ a * asForm σ b := by
  refine Form.ext_germ fun x hx => ?_
  rw [map_mul, ← Form.raw_top, ← Form.raw_top, ← Form.raw_top,
    raw_asForm, raw_asForm, raw_asForm, h, map_mul]

end Geo
end OAI.NumberTheory.Transcendence
