module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.StandardParams
public import OAI.NumberTheory.Langlands.ParamFamily.InductionAPI
public import OAI.NumberTheory.Langlands.IndFiniteAPI

import OAI.NumberTheory.Langlands.EulerData.IsInduction.Induction
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.LocalEulerFactors
import OAI.NumberTheory.Langlands.MerUnits.Local
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.IsInduction

/-! P6 fun:inductionfactors, via local parameter induction. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [ParamFamily.InductionTheory] [LocalWeil.IndFiniteAPI]

theorem inductionFactors {f : F →+* E} (h : Base f)
    (d : StandardParams F) (d' : StandardParams E) (B : Isobar E) :
    InductionFactors f B := by
  have hi : (B.ai f).standardData.IsInduction f B.standardData := by
    rw [d.euler, d'.euler]
    refine ParamFamily.isInduction_euler ?_ (d.dim _) (d'.dim _) (d.almost _) (d'.almost _)
      (fun v ↦ v.resCard_comp) (fun v ↦ v.resCard_comp)
    rw [(h.ai B default).params]
    exact ParamFamily.isInduction_ind _ _ (fun _ _ ↦ LocalWeil.indFinite_map _ _)
  have hs := d.continuation (B.ai f)
  have hl := d'.continuation B
  obtain ⟨a,ha⟩ := hs.exists_growth
  exact {
    smaller := hs
    larger := hl
    inductionLaw := hi
    infinite := fun v ↦ by
      rw [EulerData.localInfinite, hi.infinite]
      exact MerUnits.ofShifts_sum ..
    completed := hi.completedCentered_eq ha hl
    eps := ((hi.hasFE_iff ha hl _).mp (d.fe _)).unique (d'.fe B) }

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
