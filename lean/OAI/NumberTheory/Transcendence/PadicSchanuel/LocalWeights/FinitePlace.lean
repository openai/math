module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ScalarExtension

/-! # The finite place of the chosen nonarchimedean norm -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
open OAI.NumberTheory.Transcendence.Schanuel

/-- The finite place induced by the chosen nonarchimedean absolute value on `ℂ`. -/
def valuationPlace [HasFullValueGroup] : Places.FinitePlace where
  abv := UltrametricAbsoluteValue.ν
  nonarch := UltrametricAbsoluteValue.ultrametric
  nontriv := by
    obtain ⟨z,hz⟩ := HasFullValueGroup.surj 1
    exact ⟨z, hz.symm ▸ Real.one_lt_exp_iff.mpr zero_lt_one⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
