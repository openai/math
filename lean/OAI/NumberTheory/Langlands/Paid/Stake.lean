module

public import OAI.NumberTheory.Langlands.FuelBand
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Pinning by a large charge -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Paid

open MeasureTheory Set

private theorem strip {r : ℝ → ℝ} (hr : Continuous r) {k N C : ℝ} (hk : 0 ≤ k) (hN : 2*k ≤ N)
    (u : ∀ t, 0 ≤ t → t ≤ N → r t ≤ C)
    (v : ∀ t, k ≤ t → t ≤ N-k → r t ≤ 0) :
    (∫ t in Ioc 0 N, r t) ≤ 2*k*C := by
  have bound (a b c : ℝ) (h : a ≤ b) (g : ∀ t, a ≤ t → t ≤ b → r t ≤ c) :
      (∫ t in a..b, r t) ≤ (b-a)*c := by
    simpa using intervalIntegral.integral_mono_on (μ := volume) h (hr.intervalIntegrable a b)
      (continuous_const.intervalIntegrable ..) (fun t ht => g t ht.1 ht.2)
  rw [← intervalIntegral.integral_of_le (by linarith : 0 ≤ N),
    ← intervalIntegral.integral_add_adjacent_intervals (hr.intervalIntegrable 0 k)
      (hr.intervalIntegrable k N),
    ← intervalIntegral.integral_add_adjacent_intervals (hr.intervalIntegrable k (N-k))
      (hr.intervalIntegrable (N-k) N)]
  linarith [bound 0 k C hk (fun t a b => u t a (by linarith)),
    bound k (N-k) 0 (by linarith) v,
    bound (N-k) N C (by linarith) (fun t a b => u t (by linarith) b)]

open scoped NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {p : L → Prop} {d : L → ℝ}

/-- Lower bound via a cut at x, with a large charge at y. -/
theorem stake_lower (h : Paid p d) {x} (hx : p x) (y) (N : ℝ≥0) :
    2*N*d x + (N:ℝ)^2*(rk y - rdist x y) ≤
      billRaw p (d + CutTilt.bonus [(N,y)]) := by
  refine le_trans ?_ ((h.tilt [(N,y)]).cash hx N.coe_nonneg)
  simp [rdist, gap, inf_comm y x]
  exact le_of_eq (by ring)

/-- Upper bound via soft penalty k independent of N. -/
theorem stake_upper (h : Paid p d) {y} {k b : ℝ} (hk : 0 ≤ k)
    (hb : ∀ x, p x → d x ≤ b + k*rdist x y)
    (N : ℝ≥0) (hN : 2*k ≤ N) :
    billRaw p (d + CutTilt.bonus [(N,y)]) ≤ 2 * billRaw p d +
      4*k^2*rk (⊤ : L) + 2*N*b + (N:ℝ)^2*rk y := by
  let e := d + CutTilt.bonus [(N,y)]
  have g := h.toIsRaw.tilt [(N,y)]
  change IsRaw p e at g
  let f (t : ℝ) := b + N*rk y - t*rk y
  have fc : Continuous f := by unfold f; fun_prop
  have bound (t c : ℝ)
      (hu : ∀ x, k*rdist x y ≤ t*gap x y + (N-t)*gap y x + c) :
      rawProfit p e t - f t ≤ c := by
    rw [sub_le_iff_le_add]
    apply g.profit_le
    intro x hx
    specialize hu x
    rw [gap,gap,inf_comm y x] at hu
    simp [f,e]
    linarith [hb x hx]
  have u := strip (g.continuous_profit.sub fc) (C := k*rk (⊤ : L)) hk hN
    (fun t ht ht' => bound t _ (fun x => by
      have hr : rdist x y ≤ rk (⊤ : L) := by
        rw [rdist_eq]; exact (sub_le_self _ (rk_nonneg _)).trans (rk_mono le_top)
      linarith [mul_le_mul_of_nonneg_left hr hk, mul_nonneg ht (gap_nonneg x y),
        mul_nonneg (sub_nonneg.mpr ht') (gap_nonneg y x)]))
    (fun t ht ht' => bound t _ (fun x => by
      rw [rdist]
      linarith [mul_le_mul_of_nonneg_right ht (gap_nonneg x y),
        mul_le_mul_of_nonneg_right (show k ≤ N-t by linarith) (gap_nonneg y x)]))
  rw [integral_sub' g.continuous_profit.integrableOn_Ioc fc.integrableOn_Ioc] at u
  have v := integral_fuelPulse N (b+N*rk y) (rk y)
  rw [fuelPulse_eq, Ioc_eq_empty_of_le N.coe_nonneg, indicator_empty,
    show (fun _ : ℝ => (0:ℝ)) = (0 : ℝ → ℝ) from rfl, sub_zero,
    integral_indicator measurableSet_Ioc] at v
  refine h.band_upper [(N,y)] |>.trans ?_
  rw [CutTilt.weightSum_cons,CutTilt.weightSum_nil,add_zero]
  unfold f e at u
  linarith

end OAI.NumberTheory.Langlands.Paid
