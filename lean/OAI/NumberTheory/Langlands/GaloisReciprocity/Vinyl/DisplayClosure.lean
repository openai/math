module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Display
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine
import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Pressing
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.SpineClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.ExactClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure

/-!
# Closure: threshold discs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl

-- Same activations as ThresholdFinal.
open scoped Period.Canonical LocalWD.Canonical

attribute [local instance]
  _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.spine
  _root_.OAI.NumberTheory.Langlands.WeightMonodromy.spine
  _root_.OAI.NumberTheory.Langlands.WeightMonodromy.uniformModels
  backbone
  reciprocitySpine

theorem discs :
    ∃ _ : _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine, ∀ {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid], Discs T.K := by
  exact ⟨inferInstance, fun T => discsStep T⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
