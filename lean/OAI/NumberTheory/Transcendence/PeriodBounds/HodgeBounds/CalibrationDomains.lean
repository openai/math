module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RankTwoBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThermalBatch

/-!
# Thermal scopes for calibration

For archimedean estimates here, a single scale uses one fuel
(allowing all the variation in ThermalSequence). See also HodgeEstimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration

def Thermal [Digit] [OriginalSpaceLaws] (A : Arena) (k : ℝ) : Prop :=
  ∃ (F : ThermalInput) (_ : F.Policy) (_ : Fact (FlagTests.FlagTemplateLaws F.C)),
    F.MatchedTemperature ∧ F.A = A ∧ F.k = k

lemma thermal_fuel [Digit] [OriginalSpaceLaws] (F : ThermalInput)
    [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature] :
    Thermal F.A F.k :=
  ⟨F, inferInstance, inferInstance, inferInstance, rfl, rfl⟩

lemma thermal [Digit] [OriginalSpaceLaws] {α : Type} (Z : ThermalSequence α) (j : α) :
    Thermal (Z.B.arena j) (Z.K.height j) :=
  thermal_fuel (Z.fuel j)

def RankTwoEstimate : Prop :=
  ∀ [Digit] [OriginalSpaceLaws], RankTwoBound Thermal

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
