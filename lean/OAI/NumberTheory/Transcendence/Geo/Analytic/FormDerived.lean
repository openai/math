module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormGlobal
public import OAI.NumberTheory.Transcendence.Geo.Betti.Zigzag

/-! # The comparison arrows

```
Form.cx X --into--> Form.derived X <--augment-- Betti constant sheaf cochains
```

`derive` here means using Godement hypercochains. Both maps are ℂ-linear;
we give their compatibility with constants and conjugation. Also as
natural transformations: `PlotCat.smoothInto` and `PlotCat.smoothAugment`.

Performance: to avoid accidental reductions consider
`attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg` here
or in downstream files. If seeing "invalid projection" errors,
remove irreducibility attributes (especially if added also on
`CxSh.sectionCx`), or, conversely, add them on more definitions to
avoid reducing as far as the problematic projections.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg

namespace Form

variable (X : Type) [TopologicalSpace X] [Plots X]

theorem global_const :
    (shConst X).single.onGlobal.comp (Betti.coeffSection _ _) =
      (toGlobal X).comp (constCx X) :=
  Cx.Hom.ext fun _ a => CxSh.section_ext fun x _ => GA.Piece.ext <|
    ((germ (show x ∈ (⊤ : Opens X) from trivial)).commutes (Cx.single.val a)).symm

/-- Derived global sections of smooth forms. -/
abbrev derived := (sh X).cx.Rsections

/-- Smooth global to derived. -/
def into : cx X ⟶ₖ derived X :=
  (sh X).cx.intoRsections.comp (toGlobal X)

theorem into_linear : (into X).Linear ℂ :=
  (CxSh.intoRsections_linear _).comp toGlobal_linear

/-- Constant-sheaf to smooth derived map. -/
def augment :
    (CxSh.const (TopSite X) (Cx.single 0 ℂ)).Rsections ⟶ₖ derived X :=
  (shConst X).single.rg

theorem augment_linear : (augment X).Linear ℂ :=
  (shConst X).single_linear.rg

theorem augment_const :
    (augment X).comp (Betti.coeffUnit _ _) = (into X).comp (constCx X) := by
  rw [augment, Betti.coeffUnit, ← Cx.Hom.comp_assoc, ← CxSh.Hom.intoRsections,
    into, Cx.Hom.comp_assoc, Cx.Hom.comp_assoc, global_const]

def derivedBar : derived X ⟶ₖ derived X := shBar.cx.rg

theorem derivedBar_semi : (derivedBar X).Semilinear (starRingEnd ℂ) :=
  shBar_const.semilinear.rg

theorem into_bar :
    (derivedBar X).comp (into X) = (into X).comp barCx := by
  rw [derivedBar, into, ← Cx.Hom.comp_assoc, ← CxSh.Arrow.intoRsections,
    Cx.Hom.comp_assoc, toGlobal_bar]
  exact (Cx.Hom.comp_assoc ..).symm

theorem augment_bar :
    (derivedBar X).comp (augment X) =
      (augment X).comp
        (CxSh.Arrow.const (.id _) (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)).rg := by
  rw [derivedBar, augment, ← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp,
    ← CxSh.Arrow.rg_comp]
  exact congrArg CxSh.Arrow.rg (shBar_const (X := X)).single

variable {X} {Y : Type} [TopologicalSpace Y] [Plots Y]
  (f : C(X,Y)) (hf : ∀ x, SmoothAt f x)

def derivedPull : derived Y ⟶ₖ derived X := (shMap f hf).cx.rg

theorem derivedPull_linear : (derivedPull f hf).Linear ℂ :=
  (shMap_const f hf).linear.rg

theorem into_pull :
    (derivedPull f hf).comp (into Y) =
      (into X).comp (pullCx (V := ⊤) f (fun x _ => hf x) (fun _ _ => trivial)) := by
  rw [derivedPull, into, into, ← Cx.Hom.comp_assoc, ← CxSh.Arrow.intoRsections,
    Cx.Hom.comp_assoc, toGlobal_pull]
  exact (Cx.Hom.comp_assoc ..).symm

theorem augment_pull :
    (derivedPull f hf).comp (augment Y) =
      (augment X).comp (CxSh.Arrow.const (TopSite.map f) (.id _)).rg := by
  rw [derivedPull, augment, augment, ← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow,
    ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp]
  exact congrArg CxSh.Arrow.rg (shMap_const f hf).single

end Form

namespace PlotCat

open CategoryTheory Opposite

variable (k : Reg)

abbrev smoothDerived := (smoothCoeffs k).Rsections

def smoothInto : Cx.NatX (forms k) (smoothDerived k) :=
  (smoothCoeffs k).intoRsections.comp (formsToGlobal k)

theorem smoothInto_app (X : (PlotCat.{0} k)ᵒᵖ) :
    (smoothInto k).app X = Form.into X.unop := rfl

theorem smoothInto_linear : (smoothInto k).Linear ℂ :=
  fun X => Form.into_linear X.unop

/-- Betti constant-sheaf cochains. Definitionally
`(forgetTop k).op ⋙ Betti.sheafTheory ℂ`. -/
abbrev bettiCx := (Coeffs.const (sites k) (Cx.single 0 ℂ)).Rsections

def smoothAugment : Cx.NatX (bettiCx k) (smoothDerived k) :=
  (smoothConst k).single.rg

theorem smoothAugment_linear : (smoothAugment k).Linear ℂ :=
  (smoothConst k).single_linear.rg

theorem smoothAugment_app (X : (PlotCat.{0} k)ᵒᵖ) :
    (smoothAugment k).app X = Form.augment X.unop := rfl

def smoothDerivedBar : Cx.NatX (smoothDerived k) (smoothDerived k) :=
  (smoothBar k).cx.rg

theorem smoothDerivedBar_app (X : (PlotCat.{0} k)ᵒᵖ) :
    (smoothDerivedBar k).app X = Form.derivedBar X.unop := rfl

theorem smoothDerivedBar_semi : (smoothDerivedBar k).Semilinear (starRingEnd ℂ) :=
  (smoothBar_const k).semilinear.rg

theorem smoothInto_bar :
    (smoothDerivedBar k).comp (smoothInto k) =
      (smoothInto k).comp (formsBar k) := by
  apply Cx.NatX.ext
  intro X
  rw [Cx.NatX.comp_app, Cx.NatX.comp_app, smoothDerivedBar_app, smoothInto_app]
  exact Form.into_bar X.unop

theorem smoothAugment_bar :
    (smoothDerivedBar k).comp (smoothAugment k) =
      (smoothAugment k).comp
        (Coeffs.Hom.const (sites k) (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)).rg := by
  rw [smoothDerivedBar, smoothAugment, ← Coeffs.Hom.rg_arrow, ← Coeffs.Hom.rg_arrow,
    ← Coeffs.Arrow.rg_comp, ← Coeffs.Arrow.rg_comp]
  exact congrArg Coeffs.Arrow.rg (smoothBar_const k).single

theorem bettiCx_eq : bettiCx k = (forgetTop k).op ⋙ Betti.sheafTheory ℂ := rfl

end PlotCat
end OAI.NumberTheory.Transcendence.Analytic
