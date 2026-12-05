module

public import Mathlib.Analysis.InnerProductSpace.PiL2

namespace OAI

/-!
# Torsion coefficients in the calibration inequality

Use coefficients of wedging with a complex three-form. Thus `N i` is the
coefficient of top degree in `N ∧ e^i` in an oriented adapted coframe.
`short` measures just the part of N that couples to the P-derivatives; in
the weighted estimate the cost for Q-derivatives is substantially smaller.
-/

set_option autoImplicit false

@[expose] public noncomputable section
namespace Yamabe.Monopole.Calibration

open Complex (I)

/-- Coefficients of wedging with N. -/
abbrev WedgeCoefficients := EuclideanSpace ℂ (Fin 4)

/-- Size of the P-coupled part. -/
def short (N : WedgeCoefficients) : ℝ :=
  Real.sqrt ((‖N 0 + I * N 1‖ ^ 2 + ‖N 2 + I * N 3‖ ^ 2) / 4)

/-- Ramp torsion condition, with `h` the pointwise calibration weight. -/
def Ramp (h : ℝ) (N : WedgeCoefficients) : Prop :=
  short N ≤ 0.8 ∧ ‖N‖ ^ 2 ≤ h / 8

theorem short_nonneg (N : WedgeCoefficients) : 0 ≤ short N := Real.sqrt_nonneg _

theorem short_sq (N : WedgeCoefficients) :
    short N ^ 2 = (‖N 0 + I * N 1‖ ^ 2 + ‖N 2 + I * N 3‖ ^ 2) / 4 :=
  Real.sq_sqrt (by positivity)

theorem split_short (N : WedgeCoefficients) :
    short N ^ 2 + (‖N 0 - I * N 1‖ ^ 2 + ‖N 2 - I * N 3‖ ^ 2) / 4 = ‖N‖ ^ 2 / 2 := by
  rw [short_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  have p (a b : ℂ) : ‖a + I * b‖ ^ 2 + ‖a - I * b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    rw [parallelogram_law_with_norm ℂ, norm_mul, Complex.norm_I, one_mul]
  linear_combination p (N 0) (N 1) / 4 + p (N 2) (N 3) / 4

theorem short_le_norm (N : WedgeCoefficients) : short N ≤ ‖N‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [split_short N, sq_nonneg ‖N‖, sq_nonneg ‖N 0 - I * N 1‖,
    sq_nonneg ‖N 2 - I * N 3‖]

theorem Ramp.of_small {h : ℝ} (hh : 2 ≤ h) {N : WedgeCoefficients} (hN : ‖N‖ ≤ 1 / 2) :
    Ramp h N :=
  ⟨(short_le_norm N).trans (hN.trans (by norm_num)), by
    have : ‖N‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
    linarith⟩

@[fun_prop] theorem continuous_short : Continuous short := by
  unfold short
  fun_prop

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Kinetic part of the calibration expression. -/
def kinetic (h : ℝ) (w : Fin 4 → V) : ℝ :=
  2 * (∑ i, ‖w i‖ ^ 2) +
    (2*h - 2)*(‖w 0 + I • w 1‖ ^ 2 + ‖w 2 + I • w 3‖ ^ 2)

theorem kinetic_lower {h : ℝ} (hh : 1 ≤ h) (w : Fin 4 → V) :
    2 * (∑ i, ‖w i‖ ^ 2) ≤ kinetic h w :=
  le_add_of_nonneg_right (mul_nonneg (by linarith) (by positivity))

theorem kinetic_nonneg {h : ℝ} (hh : 1 ≤ h) (w : Fin 4 → V) :
    0 ≤ kinetic h w :=
  le_trans (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (kinetic_lower hh w)

end

end Yamabe.Monopole.Calibration

end

end OAI
