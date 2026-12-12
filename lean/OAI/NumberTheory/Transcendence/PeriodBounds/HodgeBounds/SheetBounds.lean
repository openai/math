module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.JointEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.FixedRecentering
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces

/-!
# Promise at the sheet

Use the young room, including its realization filter,
for calibration. Convenience notation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open scoped Alphabet

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]

theorem SynchronizedShift.jointEstimate (a : F.SynchronizedShift F.A) : a.season.SimultaneousHodgeBounds := by
  refine a.promises.jointEstimate Fact.out ?_
  intro n X _ u _
  rw [sheet, flask, mul_zero]
  rfl

abbrev SynchronizedShift.Listener (a : F.SynchronizedShift F.A) := a.G.Cast F (Dome F.C F.Bin)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
