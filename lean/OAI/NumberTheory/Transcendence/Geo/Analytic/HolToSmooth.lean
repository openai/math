module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormOfHol
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDerived
public import OAI.NumberTheory.Transcendence.Geo.Log.HolSpace

/-! # Holomorphic-to-smooth comparison arrows

* `Form.globalOfHol X`: global holomorphic forms → `Form.cx X`
  (with explicit germs). `Form.derivedOfHol X`: map on derived sections.
* `PlotCat.holToForms`, `holToDerived`, same as maps of diagrams. Commuting
  squares for `into` and augmentation.

The latter augmentation is here written `holConst.single.rg`.
It is definitionally the same as `holAugment` (in `Geo.Log.Constants`).
`holSections` here uses `DiffSpace.sections.eval holSpaces`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

open CategoryTheory Opposite

attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg

namespace Form

variable (X : Type) [TopologicalSpace X] [Plots X]

def globalOfHol : (holDiff X).cdga.cx.globalCx ⟶ₖ cx X :=
  (ofGlobal X).comp (shOfHol X).cx.global

theorem globalOfHol_linear : (globalOfHol X).Linear ℂ :=
  ofGlobal_linear.comp (show (shOfHol X).cx.global.Linear ℂ from
    (shOfHol_const X).linear.onSection _)

@[simp] theorem toGlobal_ofHol :
    (toGlobal X).comp (globalOfHol X) = (shOfHol X).cx.global :=
  toGlobal_square.mpr rfl

variable {X}

theorem topGerm_globalOfHol (x : X) :
    (topGerm x).comp (globalOfHol X) = (ofHol x).cx.comp ((holDiff X).cdga.cx.gEval x) := by
  rw [globalOfHol, ← Cx.Hom.comp_assoc, topGerm_ofGlobal]
  rfl

variable {i : ℤ}

theorem raw_globalOfHol (s : (holDiff X).cdga.cx.globalCx.E i) (x : X) :
    (val ((globalOfHol X).f i s)).raw x =
      (ofHol x).f ((((holDiff X).cdga.cx.gEval x).f i s).val) := by
  rw [← topGerm_val]
  change (((topGerm x).comp (globalOfHol X)).f i s).val = _
  rw [topGerm_globalOfHol]
  rfl

variable (X)

def derivedOfHol : (holDiff X).cdga.cx.Rsections ⟶ₖ derived X :=
  (shOfHol X).cx.rg

theorem derivedOfHol_linear : (derivedOfHol X).Linear ℂ :=
  (shOfHol_const X).linear.rg

theorem derivedOfHol_into :
    (derivedOfHol X).comp (holDiff X).cdga.cx.intoRsections =
      (into X).comp (globalOfHol X) := by
  rw [derivedOfHol, into, Cx.Hom.comp_assoc, toGlobal_ofHol]
  exact (CxSh.Arrow.intoRsections _).symm

theorem derivedOfHol_augment :
    (derivedOfHol X).comp (DiffSh.hol_over (holLog X)).constMap.single.rg =
      augment X := by
  rw [derivedOfHol, augment, ← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp,
    ← CxSh.Hom.rg_arrow]
  apply congrArg CxSh.Arrow.rg
  refine (shOfHol_const X).single.trans ?_
  change (shConst X).single.arrow.comp
      (CxSh.Arrow.const (.id _) (Cx.single.map 0 (AddMonoidHom.id ℂ))) = _
  rw [Cx.single.map_id]
  change (shConst X).single.arrow.comp (.id _) = _
  rw [CxSh.Arrow.comp_id]

end Form

namespace PlotCat

@[implicit_reducible]
def holSections : (PlotCat.{0} .hol)ᵒᵖ ⥤ Cx :=
  DiffSpace.sections.eval holSpaces

instance : Cx.ScalarF ℂ holSections := DiffSpace.sections.scalars holScalars

def holInto : Cx.NatX holSections holDR := holCoeffs.intoRsections

theorem holInto_linear : holInto.Linear ℂ := holCoeffs.intoRsections_linear

def holToForms : Cx.NatX holSections (forms .hol) :=
  (formsOfGlobal .hol).comp holToSmooth.cx.global

theorem holToForms_app (X : (PlotCat.{0} .hol)ᵒᵖ) :
    holToForms.app X = Form.globalOfHol X.unop := rfl

theorem holToForms_linear : holToForms.Linear ℂ :=
  fun X => Form.globalOfHol_linear X.unop

def holToDerived : Cx.NatX holDR (smoothDerived .hol) :=
  holToSmooth.cx.rg

theorem holToDerived_app (X : (PlotCat.{0} .hol)ᵒᵖ) :
    holToDerived.app X = Form.derivedOfHol X.unop := rfl

theorem holToDerived_linear : holToDerived.Linear ℂ :=
  fun X => Form.derivedOfHol_linear X.unop

theorem holToDerived_into :
    holToDerived.comp holInto = (smoothInto .hol).comp holToForms :=
  Cx.NatX.ext fun X => Form.derivedOfHol_into X.unop

theorem holToDerived_augment :
    holToDerived.comp holConst.single.rg = smoothAugment .hol :=
  Cx.NatX.ext fun X => Form.derivedOfHol_augment X.unop

end PlotCat
end OAI.NumberTheory.Transcendence.Analytic
