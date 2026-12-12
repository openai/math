module

public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

/-! The Tate line in Hodge comparison systems. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

/-- Tate system ℚ(1). -/
def hTate : HSys Unit where
  P := gl1.symm tatePeriodUnit
  T t := gl1.symm (t.1 * t.2)⁻¹

@[simp]
lemma gl1_hTate_P : gl1 hTate.P = tatePeriodUnit := gl1.apply_symm_apply _

lemma hTate_P_apply : hTate.P () () = tatePeriod := rfl

@[simp]
lemma gl1_hTate_T (t : HT) : gl1 (hTate.T t) = (t.1 * t.2)⁻¹ := gl1.apply_symm_apply _

lemma hTate_tateAction : hTate.TateAction id := gl1_hTate_T

end OAI.NumberTheory.Transcendence.Groups
