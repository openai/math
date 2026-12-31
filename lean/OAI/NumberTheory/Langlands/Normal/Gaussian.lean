module

public import OAI.NumberTheory.Langlands.Normal.Tail
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian calls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Normal

open MeasureTheory Set Filter Topology Real ProbabilityTheory

theorem pdf : gaussianPDFReal 0 1 = density := by
  ext
  simp [gaussianPDFReal, density]

theorem gaussian_Ioi (x : ℝ) : (gaussianReal 0 1).real (Ioi x) = tail x := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero, pdf, ← tail,
    ENNReal.toReal_ofReal (tail_pos x).le]

theorem gaussian_Ici (x : ℝ) : (gaussianReal 0 1).real (Ici x) = tail x := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero, pdf,
    integral_Ici_eq_integral_Ioi, ← tail, ENNReal.toReal_ofReal (tail_pos x).le]

theorem gaussian_sq (s : ℝ) :
    gaussianReal 0 (s ^ 2).toNNReal = (gaussianReal 0 1).map (s * ·) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  exact congrArg _ (NNReal.eq <| Real.coe_toNNReal _ (sq_nonneg _))

theorem gaussian_sq_Ici {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (gaussianReal 0 (s ^ 2).toNNReal).real (Ici x) = tail (x / s) := by
  rw [gaussian_sq, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ici]
  have : (s * ·) ⁻¹' Ici x = Ici (x / s) := by ext; simp [div_le_iff₀' hs]
  rw [this]
  exact gaussian_Ici _


/-- Standard Gaussian positive-part integral. -/
def call (x : ℝ) := density x - x * tail x

theorem gaussian_call (x : ℝ) :
    (∫ y, max (y - x) 0 ∂gaussianReal 0 1) = call x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, pdf]
  have e : (fun y => density y • max (y - x) 0) =
      (Ioi x).indicator (fun y => density y * (y - x)) := by
    ext y
    rcases lt_or_ge x y with hy|hy
    · simp [hy, max_eq_left (sub_nonneg.mpr hy.le)]
    · simp [hy.not_gt, max_eq_right (sub_nonpos.mpr hy)]
  rw [e, integral_indicator measurableSet_Ioi, call]
  rw [show density x - x * tail x = 0 - (x * tail x - density x) by ring]
  apply integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun y => x * tail y - density y)
  · intro y _
    convert ((tail_deriv y).const_mul x).sub (density_deriv y) using 1; try rfl
    ring
  · exact fun y h => mul_nonneg (density_pos y).le (sub_nonneg.mpr (mem_Ioi.mp h).le)
  · simpa using (tail_tendsto.const_mul x).sub density_tendsto

theorem gaussian_sq_call {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    (∫ y, max (y - s * x) 0 ∂gaussianReal 0 (s ^ 2).toNNReal) = s * call x := by
  rw [gaussian_sq, integral_map (by fun_prop) (by fun_prop), ← gaussian_call,
    ← integral_const_mul]
  congr 1
  ext y
  rw [mul_max_of_nonneg _ _ hs, mul_sub, mul_zero]


theorem call_deriv (x : ℝ) : HasDerivAt call (-tail x) x := by
  convert (density_deriv x).sub ((hasDerivAt_id' x).mul (tail_deriv x)) using 1 <;> try rfl
  ring

theorem call_strictAnti : StrictAnti call :=
  strictAnti_of_deriv_neg fun x => by rw [(call_deriv x).deriv]; exact neg_lt_zero.mpr (tail_pos x)

theorem call_pos (x : ℝ) : 0 < call x := by
  have : 0 ≤ call (x + 1) := by
    rw [← gaussian_call]
    exact integral_nonneg fun _ => le_max_right ..
  exact this.trans_lt (call_strictAnti (lt_add_one x))

theorem call_le_tail {x : ℝ} (hx : 0 < x) : call x ≤ tail x / x := by
  rw [call, sub_le_iff_le_add]
  refine ((div_le_iff₀ hx).mp (leading_le_tail_mul hx)).trans_eq ?_
  field_simp
  ring

theorem call_le_density {x : ℝ} (hx : 0 < x) : call x ≤ density x / x ^ 2 := by
  rw [sq, ← div_div]
  exact (call_le_tail hx).trans (div_le_div_of_nonneg_right (tail_le_leading hx) hx.le)

end OAI.NumberTheory.Langlands.Normal
