module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.GammaSections
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule

/-! # Module sections and dense maps -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Γₘ

open CategoryTheory

variable {k : Type} [CommRing k] {D E : Display k} {R : Type} [Ring R]
variable [IsSite D] [IsSite E] {P : E.Testᵒᵖ ⥤ ModuleCat.{1} R}

theorem res_bijective (F : DisplayMap D E) [IsDense F] (h : Presheaf.IsSheaf E.J P) :
    Function.Bijective (res (F := P) F.functor) :=
  (asSections (P := F.functor.op ⋙ P)).symm.bijective.comp <|
    (F.sections_bijective _ (isSheaf_module_iff.mp h)).comp asSections.bijective

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Γₘ
