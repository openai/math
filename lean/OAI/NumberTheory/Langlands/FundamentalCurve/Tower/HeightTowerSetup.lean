module

public import OAI.NumberTheory.Langlands.FormComplete
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Coherence
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.Base.BaseScalar
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Tower height setup
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

public theorem heightSetup [TowerCompletionAPI] [LevelCoverAPI] [BaseFormCompleteAPI]
    {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] :
    T.HeightSetup where
  setup L _ :=
    { group := inferInstance
      scalar := B.heightScalar_valid
      coherent := inferInstance
      scales := L.scales
      continuous := L.continuous
      form := fun _ => B.formComplete }
  quotient := fun _ _ h => Level.quotient_of_le h

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
