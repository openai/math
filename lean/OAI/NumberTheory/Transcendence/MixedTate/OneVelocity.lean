module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.RAPI
public import OAI.NumberTheory.Transcendence.MixedTate.OneField
public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Velocity

/-!
Velocity inputs on 1-motives.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups

def OneGeneric : Prop :=
  IsOneMotivic.IsHGeneric id

theorem F1_le_shortField [RealizationTheory] {p : RSys.Pred qbar HT} (h : IsOneMotivic ≤ p) :
    F1 ≤ shortField p := by
  rw [F1_eq]
  refine RSys.Pred.periodField_mono ?_
  rintro n _ _ X ⟨M,f,hf⟩
  exact ⟨h _ _ _ _ hf.realizes.isOneMotivic,-2,by rw [hf.W]; rfl,by rw [hf.W]; rfl⟩

end OAI.NumberTheory.Transcendence.MixedTate
