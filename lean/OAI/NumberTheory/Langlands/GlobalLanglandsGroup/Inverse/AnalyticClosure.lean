module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.AnalyticResult
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.AnalyticUpper
import OAI.Analysis.Langlands.LaplaceGrowth
import OAI.NumberTheory.Langlands.MerUnits.GammaMer

/-!
# The analytic upper estimate
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open Analysis.Langlands

open MeasureTheory Filter Set

theorem analyticResult : AnalyticResult where
  upper := analyticUpper_of_gamma (fun _ => MerUnits.isVerticalPoly_Gammaℝ_ratio _ _)
  zero {f} hf he a := by
    obtain ⟨s, hs, hs'⟩ := he
    obtain ⟨d, hd, hd'⟩ := (Eventually.and hs (eventually_gt_atTop (a / 2))).exists
    rw [energy, show a = 2 * (a / 2) by ring,
      plancherel_poly (F := fun _ ↦ 0) (d := d) (a := a / 2 - 1) (b := d)
        (σ := a / 2) hf ⟨by linarith, le_rfl⟩ _ (differentiableOn_const _) _ ⟨by linarith, hd'⟩]
    · simp
    · exact fun z hz ↦ (hs' (show z.re ∈ s from hz ▸ hd)).imp_right Eq.symm
    · exact ⟨0, 0, by simp⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
