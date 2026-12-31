module

public import OAI.NumberTheory.Langlands.LocInduction
public import OAI.NumberTheory.Langlands.ParamFamily.IsInduction.InductionDefs
public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam

/-! Bridge from localization formula to Euler induction criterion. -/

public section

open NumberField
open scoped Classical

namespace OAI.NumberTheory.Langlands

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem ParamFamily.isInduction_ind {f : F →+* E} (Q : ParamFamily.Actual E) (b : LocalMaps f)
    (h : ∀ v (w : LocalMaps.FinFiber f v),
      Param.IndFinite v.Comp w.val.Comp (b.weilFin v w)) :
    (Q.ind b).IsInduction f Q where
  finite v := ⟨b.weilFin v, h v, rfl⟩
  infinite v := ⟨b.infinite v, b.cont_inf v, rfl⟩

open GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {ι : ClosureHom ℚ F} {κ : ClosureHom ℚ E}
  [HasLoc K] [LocMackey K]

theorem Param.isInduction_locFamily (a : MotionArc K ι κ) (Q : Param (ZF K κ))
    (b : LocalMaps a.f.base)
    (h : ∀ v (w : LocalMaps.FinFiber a.f.base v),
      Param.IndFinite v.Comp w.val.Comp (b.weilFin v w)) :
    (Q.ind a.map).locFamily.IsInduction a.f.base Q.locFamily := by
  rw [locFamily_ind a b]
  exact Q.locFamily.isInduction_ind b h

end OAI.NumberTheory.Langlands
