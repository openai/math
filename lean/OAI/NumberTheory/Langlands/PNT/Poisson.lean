module

public import OAI.NumberTheory.Langlands.PNT.Pair
public import OAI.NumberTheory.Langlands.HadamardAPI
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.LFuncLogDeriv
import OAI.NumberTheory.Langlands.LFuncDigamma
import OAI.NumberTheory.Langlands.LocalEulerFactors

/-!
The real-part logarithmic derivative inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

open Real
variable {K : Type} [Field K] [NumberField K] {D : EulerData K} {b : ℕ}

lemma Admissible.pair (h : Admissible D b) : EulerEst.Pair D b 1 0 where
  tempered := h.tempered
  continuation := h.continuation
  fe := h.fe
  order := h.order
  p_re := rfl
  q_re := rfl
  poles z hz := (h.poles z hz).symm
  at_p := by simp [h.at_one]
  at_q := by
    obtain ⟨_,he⟩ := h.fe; rw [he.ord]; simp [h.at_one]

namespace EulerEst

def poisson (s z : ℂ) : ℝ := ((s-z)⁻¹).re

lemma poisson_eq (s z : ℂ) :
    poisson s z = (s.re-z.re) / ((s.re-z.re)^2 + (s.im-z.im)^2) := by
  simp [poisson, Complex.inv_re, Complex.normSq_apply, sq]

lemma poisson_nonneg {s z : ℂ} (hz : z.re ≤ s.re) : 0 ≤ poisson s z := by
  rw [poisson_eq]; exact div_nonneg (sub_nonneg.mpr hz) (by positivity)

lemma poisson_le {s z : ℂ} {r : ℝ} (hr : 0 < r) (hz : r ≤ ‖s-z‖) : poisson s z ≤ r⁻¹ :=
  (Complex.re_le_norm _).trans (by rw [norm_inv]; simpa using one_div_le_one_div_of_le hr hz)

/-- Absolute constant from digamma estimate. -/
@[no_expose] def dg : ℝ := (digammaℝ_bound zero_lt_one).choose

lemma dg_pos : 0 < dg := (digammaℝ_bound zero_lt_one).choose_spec.1

variable {s : ℂ}

private lemma dg_le (hs : 1 < s.re) {μ : ℂ} (hμ : 0 ≤ μ.re) :
    ‖digammaℝ (s+μ)‖ ≤ dg * (log (2+‖μ‖) + log (2+‖s‖)) := by
  refine ((digammaℝ_bound zero_lt_one).choose_spec.2 _ (by simp; linarith)).trans
    (mul_le_mul_of_nonneg_left ?_ dg_pos.le)
  rw [← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by nlinarith [norm_add_le s μ, norm_nonneg s, norm_nonneg μ])

namespace Pair
variable {p q : ℂ} (h : Pair D b p q)
include h

lemma support {z : ℂ} (hz : D.completed.ord z ≠ 0) : z.re ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨_,he⟩ := h.fe
  exact h.continuation.completed_support_tempered h.tempered he hz

private lemma dg_sum (hs : 1 < s.re) (R : ℕ) (x : ℝ) (hx : log (2+‖s‖) ≤ x) :
    ‖(D.shifts.map (fun μ => digammaℝ (s+μ))).sum‖ ≤ dg * cost D b R x := by
  have hl : 0 ≤ log (2+‖s‖) := log_nonneg (by linarith [norm_nonneg s])
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_map_le_sum_map _ _ (fun μ hμ =>
    dg_le hs (h.tempered.shifts_nonneg μ hμ))).trans ?_
  rw [Multiset.sum_map_mul_left, Multiset.sum_map_add]
  refine mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_left (le_max_right ..)) ?_) dg_pos.le
  simpa using mul_le_mul (shifts_le_sizeCost D b R) hx hl (sizeCost_pos ..).le


private lemma logd (hs : 1 < s.re) (R : ℕ) (x : ℝ) (hx : log (2+‖s‖) ≤ x) :
    (logDeriv D.completed s).re ≤ (logDeriv D.L s).re + (dg + 1) * cost D b R x := by
  rw [EulerData.logDeriv_completed (h.tempered.archFactor_ne_zero (by linarith))
    (h.continuation.L_ne_zero h.tempered.growth (by simpa))]
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re]
  have hx' : 0 ≤ x := (log_nonneg (by linarith [norm_nonneg s])).trans hx
  have hl := cost_log D b R hx'
  have hd := (Complex.re_le_norm _).trans (h.dg_sum hs R x hx)
  linarith [conductor_le_logCost D, logCost_nonneg D]

lemma inequality [Hadamard] (hs : 1 < s.re) (R : ℕ) (x : ℝ) (hx : log (2+‖s‖) ≤ x)
    (f : Finset ℂ) :
    ∑ z ∈ f, mult D z * poisson s z ≤
      (logDeriv D.L s).re + (dg+1) * cost D b R x + b * poisson s p + b * poisson s q := by
  obtain ⟨_,he⟩ := h.fe
  have hu : D.completed s ≠ 0 :=
    (D.completed.ord_eq_zero_iff s).mp
      (h.continuation.ord_completed_tempered h.tempered hs)
  have hb (z) (hz : D.completed.ord z ≠ 0) : |z.re| ≤ 1 := by
    rw [abs_of_nonneg (h.support hz).1]; exact (h.support hz).2
  have sum := h.hasSum (f := poisson s) (Hadamard.hasSum_logDeriv_re h.order hu he.eqn hb)
  simp only [smul_eq_mul] at sum
  refine (sum.summable.sum_le_tsum f ?_).trans (sum.tsum_eq.le.trans
    (add_le_add (add_le_add (h.logd hs R x hx) le_rfl) le_rfl))
  intro z _
  rcases (mult_nonneg D z).eq_or_lt with e|e
  · rw [← e, zero_mul]
  exact mul_nonneg e.le (poisson_nonneg ((h.support ((mult_pos D).mp e).ne').2.trans hs.le))

end Pair
end EulerEst
end OAI.NumberTheory.Langlands.PNT
