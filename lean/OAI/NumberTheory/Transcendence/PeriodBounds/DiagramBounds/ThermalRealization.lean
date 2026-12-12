module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.FixedRecentering
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.UniformPreparation

/-! RecoveryOrders seasons in the actual realization. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open OAI.NumberTheory.Transcendence.Schanuel Presentation CAT

open scoped Alphabet
variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]

abbrev fest (I : F.SynchronizedShift F.A) (M : ℕ → Reg F.ι) : RecoveryOrders I.G F F.Bin :=
  ⟨I.season, M, F.sheet⟩

lemma heated (I : F.SynchronizedShift F.A) (M : ℕ → Reg F.ι) : (fest I M).Hot where
  promises := I.promises
  sheet n X _ t ht := by
    change (F.flask n X _ _).val = _
    rw [ThermalInput.flask, mul_zero]
    rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
