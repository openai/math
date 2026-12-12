module

public import OAI.NumberTheory.Transcendence.Geo.Log.Diagram
public import OAI.NumberTheory.Transcendence.Geo.Log.HolSh
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PlotCat
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Diagram

/-! # Holomorphic forms, as a diagram on plot spaces -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

/-- When the target has injective log, can check equality on rings. -/
lemma PLRingSh.Arrow.ext_inj {S : Site} {T : Site} {P : PLRingSh S} {Q : PLRingSh T}
    {f g : P.Arrow Q} (h : Q.log.Injective) (e : f.base = g.base)
    (he : ∀ s, f.toMap.ring.rawMap s = g.toMap.ring.rawMap s) :
    f = g :=
  raw_ext e (PLRing.Hom.ext (RingHom.ext he) (MonoidHom.ext fun x => h.raw (by
    change Q.log.raw (f.toMap.log.rawMap x) = Q.log.raw (g.toMap.log.rawMap x)
    rw [PrelogSh.Map.comm_raw, PrelogSh.Map.comm_raw, he])))

open Analytic in
instance DiffSh.instScalarHol {X : Type} [TopologicalSpace X] {A : RingSh (TopSite X)}
    [∀ x : X, Algebra ℂ (A x)] [∀ x : X, HolRing (A x)] [A.IsHol] (P : PrelogSh A) :
    (DiffSh.hol P).cdga.cx.Scalar ℂ :=
  (DiffSh.hol_over P).constMap.scalar

namespace Analytic

abbrev holLog (X : Type) [TopologicalSpace X] [Plots X] :=
  PrelogSh.units (HolSheaf X)

/-- Ordinary holomorphic differential forms. -/
abbrev holDiff (X : Type) [TopologicalSpace X] [Plots X] :=
  DiffSh.hol (holLog X)

namespace PlotCat

abbrev holSites : Sites (PlotCat.{0} .hol) := topSites.pre (forgetTop _)

variable {X Y : PlotCat.{0} .hol}

def Hom.mapHol (f : X ⟶ Y) :
    RingSh.Map (TopSite.map f.toContinuousMap) (HolSheaf Y) (HolSheaf X) :=
  HolSheaf.map _ f.regAt

lemma Hom.mapHol_isHol (f : X ⟶ Y) : f.mapHol.IsHol :=
  HolSheaf.map_isHol _ _

abbrev holPL : PLRingCoeffs holSites where
  obj X := (holLog X).bundle
  move f := (PrelogSh.unitsMap f.mapHol).bundle
  move_id X := PLRingSh.Arrow.ext_inj (PrelogSh.units_injective _) (holSites.map_id X)
    (fun s => funext fun x => HolOs.pull_id (s x))
  move_comp f g := PLRingSh.Arrow.ext_inj (PrelogSh.units_injective _) (holSites.map_comp f g)
    (fun s => funext fun x => HolOs.pull_comp _ (f.regAt x) _ (g.regAt _) (s _))

abbrev holDiffs : DiffCoeffs holPL where
  obj X := holDiff X
  move f := DiffSh.allows_hol f.mapHol_isHol _

lemma hol_over : holDiffs.Over (fun X => (HolSheaf X).holC) where
  obj X := DiffSh.hol_over (holLog X)
  move f := f.mapHol_isHol.holC

abbrev holForms : CDGACoeffs holSites := holDiffs.cdga

abbrev holCoeffs : Coeffs holSites := holForms.cx

@[implicit_reducible]
def holConst : holForms.ConstMap ℂ := hol_over.constMap

instance : holCoeffs.Scalar ℂ := holConst.scalar

end PlotCat
end Analytic
end OAI.NumberTheory.Transcendence
