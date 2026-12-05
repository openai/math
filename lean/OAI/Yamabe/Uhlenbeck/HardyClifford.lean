module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

namespace OAI

/-! # Clifford symbols -/

namespace Yamabe.Uhlenbeck.Estimates

open scoped RealInnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The algebraic hypothesis on a first order symbol. -/
@[expose] public def Clifford (c : Fin 4 → V →L[ℝ] W) : Prop :=
  ∀ (a : Fin 4 → ℝ) (v : V), ‖∑ i, a i • c i v‖ ^ 2 = (∑ i, a i ^ 2) * ‖v‖ ^ 2

end Yamabe.Uhlenbeck.Estimates

end OAI
