module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Down
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesSite
public import Mathlib.LinearAlgebra.Complex.Module
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule

/-! Restrict scalars to ℝ. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites
open CategoryTheory

variable {k : Type} [CommRing k] {D : Display k} (P : D.Testᵒᵖ ⥤ ModuleCat.{1} ℂ)

/-- Underlying real modules. -/
def underReal : D.Testᵒᵖ ⥤ ModuleCat.{1} ℝ where
  obj X := ModuleCat.of ℝ (P.obj X)
  map f := ModuleCat.ofHom ((P.map f).hom.restrictScalars ℝ)
  map_id X := by rw [P.map_id]; rfl
  map_comp f g := by rw [P.map_comp]; rfl

theorem underReal_isSheaf (h : Presheaf.IsSheaf D.J P) :
    Presheaf.IsSheaf D.J (underReal P) :=
  isSheaf_module_iff.mpr ((isSheaf_module_iff (F := P)).mp h)

variable {P} {G : Type} [Group G] {S : Deck D G}

/-- Underlying real action. -/
def Deck.Down.underReal (a : S.Down P) : S.Down (underReal P) where
  res f := (a.res f).restrictScalars ℝ
  res_comp := a.res_comp
  res_unit := a.res_unit

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
