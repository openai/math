module

public import OAI.NumberTheory.Langlands.LevelActionAPI
public import OAI.NumberTheory.Langlands.LevelRegular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
import OAI.NumberTheory.Langlands.Base.Coherent

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem levelRegular_of_action [SingleLevelActionAPI] : LevelRegularAPI where
  regular := by
    intro B _ _ G _ _ _ _ _ m hm
    exact hm.optimizerLaws.D_regular

end OAI.NumberTheory.Langlands.FundamentalCurve
