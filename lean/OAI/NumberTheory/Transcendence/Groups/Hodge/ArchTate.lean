module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tate

/-! Tate line over any de Rham field. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups

/-- The archimedean Tate system. -/
def archTate (K : IntermediateField ℚ ℂ) : RSys K HT Unit :=
  ⟨hTate.P, hTate.T⟩

lemma archTate_qbar : archTate qbar = hTate := rfl

variable (K : IntermediateField ℚ ℂ)

@[simp] lemma gl1_archTate_P : gl1 (archTate K).P = tatePeriodUnit :=
  gl1_hTate_P

lemma archTate_P_apply : (archTate K).P () () = tatePeriod := rfl

@[simp] lemma gl1_archTate_T (t : HT) :
    gl1 ((archTate K).T t) = (t.1 * t.2)⁻¹ :=
  gl1_hTate_T t

lemma archTate_tateAction : (archTate K).TateAction id :=
  gl1_archTate_T K

end OAI.NumberTheory.Transcendence.Groups
