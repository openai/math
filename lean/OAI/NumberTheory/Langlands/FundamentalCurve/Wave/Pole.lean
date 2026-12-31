module

public import OAI.NumberTheory.Langlands.URep.Class.TimeGroupTimeMult
public import OAI.Analysis.Langlands.FourierDefs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Analysis.Langlands

variable {K : Type*} [Group K] [TopologicalSpace K]

/-- First term in (fieldidentity). -/
def poleTerm (X : URep.Class (TimeGroup K)) (h : ℝ → ℂ) : ℂ :=
  ∑' t : ℝ, X.timeMult t *
    (laplace h (1 / 2 + Complex.I * t) + laplace h (-1 / 2 + Complex.I * t))

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
