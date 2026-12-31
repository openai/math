module

public import OAI.NumberTheory.Langlands.Transverse.Flag
public import OAI.NumberTheory.Langlands.Transverse.Tails
public import OAI.NumberTheory.Langlands.TensorOp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagNRet

/-!
# Flagged projection at returning full arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

open ArithmeticIntersections Arith

structure FlagKit (r : C → ℝ) : Prop where
  tails : Tails r
  strong : Strong r
  flagged : Flagged r

/-- Strong flagged projections for both orientations. -/
class FlagAPI : Prop where
  both (A : Arith) [A.Full] [A.Trimmed] [A.DiagNRet]
    (sizes : ∀ t : ℝ, 0 ≤ t → ∃ X, len A.N X = t) :
    FlagKit (len A.N) ∧ FlagKit (fun X : A.N.op => len A.N X.unop)

end OAI.NumberTheory.Langlands.Transverse
