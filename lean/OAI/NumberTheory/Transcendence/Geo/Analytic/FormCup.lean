module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDerived
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Pairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodPairing

/-! # Cup product through the smooth-form comparison

At the cochain level; in particular a strictly compatible cup on the
middle, via the Godement cup product.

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

theorem toGlobal_cup :
    (cup X).Maps (sh X).cup.global (toGlobal X) (toGlobal X) (toGlobal X) :=
  fun _ _ _ h a b => CxSh.section_ext fun x _ =>
    (germHom (show x ∈ (⊤ : Opens X) from trivial)).cup h a b

theorem ofGlobal_cup :
    (sh X).cup.global.Maps (cup X) (ofGlobal X) (ofGlobal X) (ofGlobal X) := by
  intro i j k h s t
  apply (toGlobal_bijective _).injective
  rw [toGlobal_ofGlobal_apply, toGlobal_cup, toGlobal_ofGlobal_apply, toGlobal_ofGlobal_apply]

def derivedCup : (derived X).Pairing (derived X) (derived X) :=
  (sh X).cup.rg

theorem derivedCup_bilinear : (derivedCup X).Bilinear ℂ :=
  (shConst X).cup_bilinear.rg

theorem into_cup : (cup X).Maps (derivedCup X) (into X) (into X) (into X) :=
  (sh X).cup.maps_intoRsections.comp (toGlobal_cup X)

theorem augment_cup :
    (CxSh.Pairing.const (TopSite X) (Cx.single.mul ℂ)).rg.Maps (derivedCup X)
      (augment X) (augment X) (augment X) :=
  (shConst X).single_cup.rg

theorem derivedBar_cup :
    (derivedCup X).Maps (derivedCup X) (derivedBar X) (derivedBar X) (derivedBar X) :=
  shBar.cup.rg

variable {X} {Y : Type} [TopologicalSpace Y] [Plots Y]

theorem derivedPull_cup (f : C(X,Y)) (hf : ∀ x, SmoothAt f x) :
    (derivedCup Y).Maps (derivedCup X)
      (derivedPull f hf) (derivedPull f hf) (derivedPull f hf) :=
  (shMap f hf).cup.rg

end Form

namespace PlotCat

variable (k : Reg)

def smoothDerivedCup :
    Cx.PairingF (smoothDerived k) (smoothDerived k) (smoothDerived k) where
  app X := Form.derivedCup X.unop
  naturality f :=
    Form.derivedPull_cup f.unop.toContinuousMap fun x => (f.unop.regAt x).smoothAt

theorem smoothDerivedCup_bilinear : (smoothDerivedCup k).Bilinear ℂ :=
  fun X => Form.derivedCup_bilinear X.unop

/-- Wrapper at the type of `bettiCx` for the constant-sheaf Godement cup. -/
def bettiCxCup : Cx.PairingF (bettiCx k) (bettiCx k) (bettiCx k) where
  app X := (CxSh.Pairing.const (TopSite X.unop) (Cx.single.mul ℂ)).rg
  naturality f := (CxSh.Pairing.mapsArrow_const
    (show (Cx.single.mul ℂ).Maps (Cx.single.mul ℂ) (.id _) (.id _) (.id _) from
      fun _ _ _ _ _ _ => rfl) ((sites k).map f.unop)).rg

theorem smoothInto_cup :
    (formsCup k).Maps (smoothDerivedCup k) (smoothInto k) (smoothInto k) (smoothInto k) :=
  fun X => Form.into_cup X.unop

theorem smoothAugment_cup :
    (bettiCxCup k).Maps (smoothDerivedCup k)
      (smoothAugment k) (smoothAugment k) (smoothAugment k) :=
  fun X => Form.augment_cup X.unop

theorem smoothDerivedBar_cup :
    (smoothDerivedCup k).Maps (smoothDerivedCup k)
      (smoothDerivedBar k) (smoothDerivedBar k) (smoothDerivedBar k) :=
  fun X => Form.derivedBar_cup X.unop

end PlotCat
end OAI.NumberTheory.Transcendence.Analytic
