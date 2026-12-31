module

public import OAI.NumberTheory.Langlands.Probe.Pure.Sunlight
import OAI.NumberTheory.Langlands.Probe.Dyadic.Closure
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.Price.RelationClosure
import OAI.NumberTheory.Langlands.Price.BrodyProof

/-!
# Pure finite-price activation
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Pure

attribute [local instance] Price.relationAPI_closed Price.brody_closed

theorem daybreak {ι : Type} [Fintype ι] (d : ι → ℕ) : Daybreak d := by
  exact {
    dyadic := Dyadic.radiance d
    exists_calendar pc := calendar d _ pc
    unique := Calendar.unique
    exists_line := line_exists d
    display := Calendar.line_display
    compare pc _ w _ _ e _ hz _ b := bridge_forecast pc w e hz b
    sun pc _ _ v w := sunlight (Dyadic.radiance d) pc v w }

end OAI.NumberTheory.Langlands.Probe.Pure
