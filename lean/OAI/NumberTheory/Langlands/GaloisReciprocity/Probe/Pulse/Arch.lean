module

public import OAI.Analysis.Langlands.TimeCorr
public import OAI.NumberTheory.Langlands.ExplicitArchDefs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Data
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Rate

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse

open Analysis.Langlands

variable (p : Pulse)

/-- Autocorrelation of the weighted pulse. -/
def corr : ℝ → ℂ := timeCorr (fun t => p.f t) (fun t => p.f t)

/-- Pulse energy. -/
def energy : ℝ := (p.corr 0).re

/-- Arch cost of a single real gamma shift. -/
def arch (μ : ℂ) : ℝ := -(archDist μ p.corr).re

/-- Archimedean and Hodge-rate allowance in the budget. -/
def archRate (k : ℕ) (sharp : Bool) : ℝ :=
  p.arch 0 + p.arch 1 + rate k sharp * p.energy

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse
