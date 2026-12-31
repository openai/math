module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.Height
import OAI.NumberTheory.Langlands.HeightProof
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Final

/-! Closure of height criterion. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

open WeightMonodromy

open scoped Period.Canonical

theorem height : Height := by
  have := Hodge.Weighted.translatesTheorem
  exact heightBridge LT.height_final

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
