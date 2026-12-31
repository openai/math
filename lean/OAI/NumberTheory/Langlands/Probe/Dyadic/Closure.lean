module

public import OAI.NumberTheory.Langlands.Probe.Lucent
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.Probe.TowerClosure
import OAI.NumberTheory.Langlands.Price.RelationClosure
import OAI.NumberTheory.Langlands.Price.BrodyProof

/-!
# Generic dyadic recognition activation
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Dyadic

attribute [local instance] Price.relationAPI_closed Price.brody_closed

theorem radiance {ι : Type} [Fintype ι] (d : ι → ℕ) : Radiance d := by
  exact {
    squaring := squaring d
    box := SubLine.BoxAPI.equivalence d
    refinement pc := refinement Probe.tower d pc
    unique h k pc _ hz := h.unique k pc hz
    display h k pc _ hz := h.display k pc hz _ (DG.Strict.id_comp _)
    lucent := lucent Probe.tower }

end OAI.NumberTheory.Langlands.Probe.Dyadic
