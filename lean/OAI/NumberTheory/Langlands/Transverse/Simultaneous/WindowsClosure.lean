module

public import OAI.NumberTheory.Langlands.Transverse.ThroughArith
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor

/-!
# Closure: projection including windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

namespace Simultaneous

open ArithmeticIntersections

open MeasureTheory

variable [Abel C] [Measured C] [TensorMeasured C]
  {A : Type} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ] {X : C}

theorem windows (d : Simultaneous μ X) : d.Windows :=
  d.windows_of Arith.SlopeTensor.proved

end Simultaneous
end OAI.NumberTheory.Langlands.Transverse
