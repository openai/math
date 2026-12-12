module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.CoordinateChanges
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.CenteredTemplates
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Mask
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Sparse

/-!
# Active and sparse: wrappers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

theorem ExtendsActions.of_prerequisites : ExtendsActions where
  veil {ι} _ {C X Y g} h := by
    obtain ⟨k,s,r,t⟩ := h.mask
    exact ⟨k,s,{
      active := h
      eq x := by rw [← AdmissibleGate.act_hall]; exact r x
      more Z := {
        active := h.par (Twist.active_ident ..)
        eq x := by rw [← AdmissibleGate.act_hall]; exact t Z x
      }
    }⟩

theorem NegligiblePermutation.of_prerequisites : NegligiblePermutation where
  small := Hall.run_perm_small

end OAI.NumberTheory.Transcendence.PeriodBounds
