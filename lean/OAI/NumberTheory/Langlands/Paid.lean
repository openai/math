module

public import OAI.NumberTheory.Langlands.FuelShift

/-!
# Finite energy for one raw degree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory
open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L]

structure Paid (p : L → Prop) (d : L → ℝ) : Prop extends IsRaw p d where
  finite : fuel p d ≠ ∞

def billRaw (p : L → Prop) (d : L → ℝ) : ℝ := (fuel p d).toReal

variable [CutOK L] {p : L → Prop} {d : L → ℝ}

theorem IsRaw.paid (h : IsRaw p d) (g : Integrable (fuelKernel p d)) : Paid p d where
  toIsRaw := h
  finite := by
    rw [fuel, ← ofReal_integral_eq_lintegral_ofReal g (ae_of_all _ h.kernel_nonneg)]
    finiteness

namespace Paid

theorem integrable (h : Paid p d) : Integrable (fuelKernel p d) := by
  refine ⟨h.measurable_kernel.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h.kernel_nonneg)]
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr h.finite)
  rw [fuel, two_mul]; exact le_self_add

theorem bill (h : Paid p d) : billRaw p d = 2 * ∫ t, fuelKernel p d t := by
  rw [billRaw, fuel, ← ofReal_integral_eq_lintegral_ofReal h.integrable (ae_of_all _ h.kernel_nonneg)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg h.kernel_nonneg)]
  simp

theorem cash (h : Paid p d) {x} (hx : p x) {N : ℝ} (hN : 0 ≤ N) :
    2*N*d x - N^2*rk x ≤ billRaw p d := by
  rw [← integral_fuelPulse, h.bill]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono (integrable_fuelPulse ..) h.integrable
  intro t
  by_cases ht : t ≤ 0
  · simpa [fuelPulse,ht,ht.trans hN] using h.kernel_nonneg t
  by_cases ht' : t ≤ N
  · simpa [fuelPulse,fuelKernel,ht,ht'] using h.net_le hx t
  · simpa [fuelPulse,ht,ht'] using h.kernel_nonneg t

theorem cash_dual (h : Paid p d) {x} (hx : p x) {N : ℝ} (hN : 0 ≤ N) :
    2*N*(d x - d ⊤) - N^2*(rk (⊤ : L) - rk x) ≤ billRaw p d := by
  rw [show 2*N*(d x-d ⊤) = 2*(-N)*(d ⊤ - d x) by ring, ← neg_sq N,
    ← integral_fuelPulse, h.bill]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono (integrable_fuelPulse ..) h.integrable
  intro t
  by_cases ht : t ≤ -N
  · simpa [fuelPulse,ht,ht.trans (neg_nonpos.mpr hN)] using h.kernel_nonneg t
  by_cases ht' : t ≤ 0
  · rw [fuelPulse,ite_eq_right ht,ite_eq_left ht',fuelKernel,ite_eq_left ht']
    linarith [h.net_le hx t]
  · simpa [fuelPulse,ht,ht'] using h.kernel_nonneg t

end Paid
end OAI.NumberTheory.Langlands
