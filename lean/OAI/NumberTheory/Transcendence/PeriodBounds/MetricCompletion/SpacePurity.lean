module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Tariff

/-!
# Thermal arena space purity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open SurfaceEnergy

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]

instance : F.A.Spry where
  space X _ := Spring.pure F.R.wMap_embed zero_lt_one fun x y => by
    rw [one_mul, F.R.dist_embed]

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
