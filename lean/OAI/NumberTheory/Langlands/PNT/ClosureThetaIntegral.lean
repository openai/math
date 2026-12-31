module

public import OAI.NumberTheory.Langlands.PNT.ThetaIntegral.ThetaIntegral
import OAI.NumberTheory.Langlands.PNT.ChebStep.OnLine
import OAI.NumberTheory.Langlands.PNT.OnLine
import OAI.Analysis.Langlands.HadamardClosure
import OAI.NumberTheory.Langlands.WeilClosure

/-!
# ThetaIntegral closure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

open Analysis.Langlands

attribute [local instance] hadamard weilFormula

theorem thetaIntegral : ThetaIntegral := by
  exact sharpInput.integral

end OAI.NumberTheory.Langlands.PNT
