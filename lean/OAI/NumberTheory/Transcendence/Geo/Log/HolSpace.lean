module

public import OAI.NumberTheory.Transcendence.Geo.Log.HolDiagram
public import OAI.NumberTheory.Transcendence.Geo.Log.Space

/-!
# Spaces of holomorphic forms
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open CategoryTheory Analytic

namespace DiffSpace

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : RingSh (TopSite X)} [∀ x : X, Algebra ℂ (A x)] [∀ x : X, HolRing (A x)] [A.IsHol]
  {B : RingSh (TopSite Y)} [∀ x : Y, Algebra ℂ (B x)] [∀ x : Y, HolRing (B x)] [B.IsHol]
  {P : PrelogSh A} {Q : PrelogSh B}

@[implicit_reducible]
def hol (P : PrelogSh A) : DiffSpace where
  site := TopSite X
  pl := P.bundle
  diff := DiffSh.hol P

def holScalar (P : PrelogSh A) : (hol P).Scalar ℂ where
  val := A.holC
  over := DiffSh.hol_over P

variable {f : C(Y, X)} {g : RingSh.Map (TopSite.map f) A B}

def holMap (h : g.IsHol) (φ : P.Map Q g) : hol Q ⟶ hol P where
  arrow := φ.bundle.arrow
  allows := DiffSh.allows_hol h φ

lemma holMap_scalar (h : g.IsHol) (φ : P.Map Q g) :
    (holScalar P).Maps (holScalar Q) (RingHom.id ℂ) (holMap h φ) := h.holC

end

end DiffSpace

namespace Analytic.PlotCat

variable {X Y : PlotCat.{0} .hol}

@[implicit_reducible]
def holSpace (X : PlotCat.{0} .hol) : DiffSpace := .hol (holLog X)

def Hom.holSpace (f : X ⟶ Y) : X.holSpace ⟶ Y.holSpace :=
  DiffSpace.holMap f.mapHol_isHol (PrelogSh.unitsMap f.mapHol)

def holScalar (X : PlotCat.{0} .hol) : X.holSpace.Scalar ℂ :=
  DiffSpace.holScalar _

@[implicit_reducible]
def holSpaces : PlotCat.{0} .hol ⥤ DiffSpace where
  obj := holSpace
  map := Hom.holSpace
  map_id X := holDiffs.spaces.map_id X
  map_comp f g := holDiffs.spaces.map_comp f g

lemma holSpaces_eq : holSpaces = holDiffs.spaces := rfl

def holScalars : DiffSpace.Scalars holSpaces ℂ where
  app := holScalar
  natural f := f.mapHol_isHol.holC

/-- Holomorphic de Rham cochains on plot spaces. -/
@[implicit_reducible]
def holDR : (PlotCat.{0} .hol)ᵒᵖ ⥤ Cx :=
  DiffSpace.derived.eval holSpaces

instance : Cx.ScalarF ℂ holDR := DiffSpace.derived.scalars holScalars

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg

lemma holDR_eq : holDR = holCoeffs.Rsections := rfl

lemma holDR_scalar : (inferInstance : Cx.ScalarF ℂ holDR) =
    (inferInstance : Cx.ScalarF ℂ holCoeffs.Rsections) := rfl

end Analytic.PlotCat
end OAI.NumberTheory.Transcendence
