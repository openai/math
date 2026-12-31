module

public import OAI.NumberTheory.Langlands.FunWeil
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weil
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1

import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.BaseProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.BoxProof
import OAI.NumberTheory.Langlands.Param.FamilyOps

/-! Reciprocity via pullback. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

open Param Isobar

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
  [HasLoc K] [LocSM1 K] [HasCoeff K] [Corr K] [ParamCorr K]
  [WeilLocalization]

theorem weilReciprocity (h : LocWeil K) : WeilReciprocity ι := by
  obtain ⟨f, hf⟩ := h ι
  have he (U : Param (GW ι)) : (U.comp f).locFamily = U.weilFamily := by
    apply ParamFamily.ext
    · exact U.dim_comp _
    · funext v
      obtain ⟨b, l, hl, e⟩ := hf.finite v
      change (U.comp f).comp (locFin K ι v) = (U.weilAt v).comp (.fst _ _)
      rw [U.weilAt_eq hl]
      ext x
      rw [char_comp, char_comp, e, char_comp, char_comp]
      rfl
    · funext v
      obtain ⟨b, hl⟩ := hf.infinite v
      change (U.comp f).comp (locInf K ι v) = U.weilAt v
      rw [U.weilAt_eq hl]
      ext x
      rw [char_comp, char_comp, char_comp]
      rfl
  have hc (U : Param (GW ι)) (hu : U.Unitary) :
      (weilLift U).HasCoefficient (U.comp f) :=
    ofParams_coeff (hu.comp f) (he U)
  constructor
  · exact fun U hu ↦ (hc U hu).solves (he U)
  · intro U hu
    rw [(hc U hu).cuspidal, simple_comp_of_denseRange _ _ hf.surjective.denseRange]
  · intro U U' hu hu' e
    apply comp_injective_of_denseRange _ hf.surjective.denseRange
    dsimp only
    rw [← (hc U hu).eq, e, (hc U' hu').eq]
  · intro U A hu
    apply (boxCoeff K ι A (weilLift U)).solves
    rw [(hc U hu).eq, locFamily_mul, he U, ParamCorr.params K ι]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
