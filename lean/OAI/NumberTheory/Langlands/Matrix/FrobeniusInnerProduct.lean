module

public import OAI.NumberTheory.Langlands.Matrix.Frobenius
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Trace formula for the Frobenius inner product

For rectangular matrices, `inner_eq_trace` expresses the inner product as a
trace. For complex matrices viewed as a real inner product space,
`real_inner_eq_re_trace` takes the real part of this trace.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

section

variable {m n 𝕜 E : Type*} [Fintype m] [Fintype n]
variable [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

namespace OAI.NumberTheory.Langlands.Matrix
open _root_.Matrix

theorem inner_eq_sum (A B : Matrix m n E) :
    inner 𝕜 A B = ∑ i, ∑ j, inner 𝕜 (A i j) (B i j) := rfl

theorem inner_eq_trace (A B : Matrix m n 𝕜) :
    inner 𝕜 A B = (Aᴴ * B).trace := by
  rw [inner_eq_sum, Finset.sum_comm]
  simp [RCLike.inner_apply, Matrix.mul_apply, trace, mul_comm]

theorem real_inner_eq_re_trace (A B : Matrix m n ℂ) :
    inner ℝ A B = (Aᴴ * B).trace.re := by
  rw [← inner_eq_trace]
  simp [inner_eq_sum, RCLike.inner_apply]

end OAI.NumberTheory.Langlands.Matrix
end
