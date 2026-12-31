module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Threshold
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine
import OAI.NumberTheory.Langlands.GaloisReciprocity.ThresholdProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.SpineClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.ExactClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure

/-! Closure for Threshold. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open scoped Period.Canonical LocalWD.Canonical

attribute [local instance]
  _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.spine
  _root_.OAI.NumberTheory.Langlands.WeightMonodromy.spine
  _root_.OAI.NumberTheory.Langlands.WeightMonodromy.uniformModels
  backbone
  reciprocitySpine

theorem threshold :
    ∃ _ : _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine, ∀ {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid], Threshold T.K := by
  exact ⟨inferInstance, fun T => thresholdStep T⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
