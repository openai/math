module

public import OAI.NumberTheory.Langlands.PNT.ChebStep.Price
import OAI.NumberTheory.Langlands.PNT.ChebStep.OnLine
import OAI.NumberTheory.Langlands.HeckeLFunctions.FiniteGRHClosure
import OAI.Analysis.Langlands.HadamardClosure
import OAI.NumberTheory.Langlands.GlobalTateClosure

/-!
# Critical line closure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

open Analysis.Langlands HeckeLFunctions

attribute [local instance] finiteGRH hadamard globalTate

theorem sharpInput : ChebStep.SharpInput := by
  exact ChebStep.sharpInput (fun _ _ _ _ h => (FiniteGRH.grh h).zeros)

end OAI.NumberTheory.Langlands.PNT
