module

public import OAI.MeasureTheory.Langlands.ConvolutionOrZero

/-!
# Dyadic convolution powers
-/

@[expose] public section
noncomputable section

namespace OAI.Probability.Langlands

open MeasureTheory.Langlands

open _root_.MeasureTheory

def dyadicConv (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => μ
  | n+1 => convOrZero (dyadicConv μ n) (dyadicConv μ n)

@[simp] theorem dyadicConv_zero (μ : Measure ℝ) : dyadicConv μ 0 = μ := rfl

theorem dyadicConv_succ (μ : Measure ℝ) (n : ℕ) :
    dyadicConv μ (n+1) = convOrZero (dyadicConv μ n) (dyadicConv μ n) := rfl

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (dyadicConv μ n) := by
  induction n with
  | zero => exact ‹IsProbabilityMeasure μ›
  | succ n ih =>
    rw [dyadicConv_succ, convOrZero_eq_conv]
    infer_instance

end OAI.Probability.Langlands
