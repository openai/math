module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Modes
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.ThermalParameters

/-!
# The mode register specialization

Adapter at widths of *Arithmetic estimates* H and K.
Building on Lift and MetricCompletion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates

open OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} (k η : ℝ) (n : ℕ) (B : ι → ℕ)

/-- Width, in each replica and each through-cloud index. -/
abbrev count (i : ι) := Lift.tones k η n (B i)

abbrev single : Reg ι := Reg.mkOf fun i => Fin (count k η n B i)

/-- Doubled. -/
abbrev modes : Reg ι := (Reg.const ι Bool).prod (single k η n B)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates
