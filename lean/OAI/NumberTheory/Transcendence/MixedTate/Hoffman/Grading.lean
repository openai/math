module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Defs

/-!
# The weight grading (explicit comparator)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

structure WeightGradingOver (E : Type*) [Field E] [Algebra E ℂ] : Prop where
  total : ⨆ n, mzvSpace E n = (mzvAlgebra E).toSubmodule
  indep : iSupIndep (mzvSpace E)
  unit : 1 ∈ mzvSpace E 0
  mul : ∀ {n m : ℕ} {x y : ℂ},
    x ∈ mzvSpace E n → y ∈ mzvSpace E m → x * y ∈ mzvSpace E (n+m)
  finite : ∀ n, Module.Finite E (mzvSpace E n)

def WeightGrading : Prop := WeightGradingOver ℚ ∧ WeightGradingOver qbar

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
