module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Defs
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThermalFamilies

/-! # Batch associated to thermal systems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
namespace ThermalSequence

variable [Digit] [OriginalSpaceLaws] {α β : Type} (W : ThermalSequence α)
open LimitStates

/-- VanishingBatch batch associated to thermal systems. -/
@[implicit_reducible] def B : Batch α where
  U := W.U
  weight i := max 0 (Real.log (W.K.height i))⁻¹
  nonneg _ := le_max_left ..
  arena i := (W.fuel i).A

lemma B_eq : W.B = asBatch W.K (fun i => (W.fuel i).A) := rfl

lemma trace : W.B.Trace W.K := trace_asScale _ W.large

instance fervent : W.B.VanishingBatch where
  weight := W.trace.weight_tendsto
  flare i := inferInstanceAs (W.fuel i).A.FlagInterpolation
  fold i := inferInstanceAs (W.fuel i).A.Fold

lemma pull_B {V : Ultrafilter β} (r : RK W.U V) :
    (W.pull r).B = W.B.pull r := rfl

end ThermalSequence

end OAI.NumberTheory.Transcendence.PeriodBounds
