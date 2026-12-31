module

public import OAI.NumberTheory.Langlands.Paid
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Shortfall bound

If energy has a tangent lower bound along a segment, call prices along the
segment approach the endpoint price, with modulus.
-/

public section

namespace OAI.NumberTheory.Langlands.Paid

open MeasureTheory Set

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {p : L → Prop} {d e m : L → ℝ}

/-- Quantitative lower bound on profit along a segment. -/
theorem shortfall (hd : Paid p d) (he : Paid p e) (hm : Paid p m)
    {r a : ℝ} (hr : r ∈ Ioc (0:ℝ) 1)
    (eq : ∀ x, m x = (1-r^2)*d x + r^2*e x)
    (h : billRaw p d + r^2 * a ≤ billRaw p m)
    (t : ℝ) :
    (1-r^2) * rawProfit p d t ≤ rawProfit p m t +
      r * (rk (⊤ : L) + (billRaw p e - a)/2) := by
  have hv : 0 ≤ 1-r^2 := by nlinarith [hr.1,hr.2]
  let k (u : ℝ) := (1-r^2)*fuelKernel p d u + r^2*fuelKernel p e u - fuelKernel p m u
  have kp u : k u = (1-r^2)*rawProfit p d u + r^2*rawProfit p e u - rawProfit p m u := by
    unfold k fuelKernel
    rw [eq]
    split_ifs <;> ring
  have kn u : 0 ≤ k u := by
    rw [kp, sub_nonneg]
    apply hm.toIsRaw.profit_le
    intro x hx
    rw [eq]
    linarith [mul_le_mul_of_nonneg_left (hd.net_le hx u) hv,
      mul_le_mul_of_nonneg_left (he.net_le hx u) (sq_nonneg r)]
  let c := (1-r^2)*rawProfit p d t - rawProfit p m t - r*rk (⊤ : L)
  have kc : (Ioc (t-r) t).indicator (fun _ => c) ≤ k := by
    intro u
    by_cases hu : u ∈ Ioc (t-r) t
    · rw [indicator_of_mem hu,kp]
      have diff := le_trans (le_abs_self _) (hm.profit_lipschitz u t)
      rw [abs_of_nonpos (sub_nonpos.mpr hu.2)] at diff
      unfold c
      linarith [mul_nonneg (sq_nonneg r) (he.profit_nonneg u),
        mul_le_mul_of_nonneg_left (hd.profit_anti hu.2) hv,
        mul_le_mul_of_nonneg_left hu.1.le (rk_nonneg (⊤ : L))]
    · rw [indicator_of_notMem hu]; exact kn u
  have i := hd.integrable.const_mul (1-r^2)
  have j := he.integrable.const_mul (r^2)
  have ik : Integrable k := (i.add j).sub hm.integrable
  have b := integral_mono ((integrable_indicator_iff measurableSet_Ioc).mpr
    continuous_const.integrableOn_Ioc) ik kc
  unfold k at b
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le (by linarith [hr.1] : t-r ≤ t)] at b
  rw [integral_sub _ hm.integrable, integral_add i j,
    integral_const_mul, integral_const_mul] at b
  · apply le_of_mul_le_mul_left _ hr.1
    unfold c at b
    rw [hd.bill,hm.bill] at h
    rw [he.bill]
    linarith only [b,h,mul_nonneg (sq_nonneg r) (integral_nonneg (μ := volume) hd.kernel_nonneg)]
  · exact i.add j

end OAI.NumberTheory.Langlands.Paid
