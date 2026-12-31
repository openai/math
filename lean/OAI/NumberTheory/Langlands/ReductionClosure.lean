module

public import OAI.NumberTheory.Langlands.Reduction
public import OAI.NumberTheory.Langlands.MahlerProof
import OAI.NumberTheory.Langlands.ReductionPack.PackInduction
import OAI.NumberTheory.Langlands.ReductionPack.PackTail
import OAI.LieTheory.Langlands.HaarClosure

/-!
# Closure: automorphic reduction theory
-/

public section

namespace OAI.NumberTheory.Langlands

open LieTheory.Langlands

attribute [local instance] haveUnipotentDHaar

theorem reductionTheory : ReductionTheory where
  finite n _ := (ReductionPack.strong (NeZero.pos n)).tail.1
  tail n _ := (ReductionPack.strong (NeZero.pos n)).tail.2

theorem hasFiniteVolume : HasFiniteVolume :=
  reductionTheory.toHasFiniteVolume

end OAI.NumberTheory.Langlands
