module

public import OAI.NumberTheory.Transcendence.Shared.HullApprox
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Hull costs of Taylor coefficients

Approximate combinations are convex predicates, hence well-behaved under Cauchy averaging.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence

open Real (exp)
open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] {r : ℝ} {z : ℂ} {f : ℂ → E}

theorem circleAverage_mem_closure [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set E} (hs : Convex ℝ s) (hr : 0 ≤ r)
    (hf : ContinuousOn f (sphere z r)) (hm : ∀ w ∈ sphere z r, f w ∈ s) :
    Real.circleAverage f z r ∈ closure s := by
  rw [Real.circleAverage_eq_intervalAverage]
  apply hs.set_average_mem_closure
  · rw [Set.uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  · rw [Set.uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · exact .of_forall fun θ => hm _ (circleMap_mem_sphere _ hr θ)
  · rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact (hf.circleIntegrable hr).1

variable [NormedSpace ℂ E]
  {S : Set E} {h p : ℝ}

theorem HullApprox.of_mem_closure {x : E}
    (hx : x ∈ closure {z | HullApprox S h p z}) {h' : ℝ} (hh : h < h') :
    HullApprox S h' p x := by
  have hb := Real.exp_lt_exp.mpr hh
  have he := Real.exp_lt_exp.mpr (sub_lt_sub_right hh p)
  obtain ⟨z, ⟨hz, y, hy, hy', herr⟩, hdist⟩ := Metric.mem_closure_iff.mp hx _
    (lt_min (sub_pos.mpr hb) (sub_pos.mpr he))
  rw [dist_eq_norm, lt_min_iff, lt_sub_iff_add_lt, lt_sub_iff_add_lt] at hdist
  exact ⟨by
    rw [← sub_add_cancel x z]
    exact (norm_add_le ..).trans ((add_le_add le_rfl hz).trans hdist.1.le),
    y, hy.mono hb.le, hy'.trans hb.le, by
      rw [← sub_add_sub_cancel x z y]
      exact (norm_add_le ..).trans ((add_le_add le_rfl herr).trans hdist.2.le)⟩

variable [CompleteSpace E]

theorem iteratedDeriv_coeff_eq_circleAverage (hr : 0 < r) (n : ℕ)
    (hf : DiffContOnCl ℂ f (ball z r)) :
    (n.factorial : ℂ)⁻¹ • iteratedDeriv n f z =
      Real.circleAverage (fun w => ((w-z)^n)⁻¹ • f w) z r := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have hh := hf.circleIntegral_one_div_sub_center_pow_smul hr n
  simp only [one_div, pow_succ, mul_inv_rev] at hh
  simp only [smul_smul]
  rw [hh, smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

/-- If circle values have bounded expansions, so do Taylor coefficients
(after paying a Cauchy factor). -/
theorem hullApprox_iteratedDeriv (n : ℕ) {k : ℝ} (hr : exp (-k) ≤ r)
    (hf : DiffContOnCl ℂ f (ball z r))
    (hb : ∀ w ∈ sphere z r, HullApprox S h p (f w)) :
    HullApprox S (n * k + h + 1) p ((n.factorial : ℂ)⁻¹ • iteratedDeriv n f z) := by
  have hr' := (Real.exp_pos _).trans_le hr
  have hw {w} (h : w ∈ sphere z r) : ‖w - z‖ = r := by
    rw [← dist_eq_norm]; exact h
  rw [iteratedDeriv_coeff_eq_circleAverage hr' _ hf]
  refine HullApprox.of_mem_closure ?_ (lt_add_of_pos_right _ zero_lt_one)
  refine circleAverage_mem_closure (HullApprox.convex S _ _) hr'.le ?_ ?_
  · exact ContinuousOn.smul
      (((continuousOn_id.sub continuousOn_const).pow n).inv₀ fun _ h =>
        pow_ne_zero _ (norm_pos_iff.mp (hr'.trans_eq (hw h).symm)))
      (hf.continuousOn_ball.mono sphere_subset_closedBall)
  · intro w hm
    refine (hb w hm).smul ?_
    rw [norm_inv, norm_pow, hw hm, ← inv_pow, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (inv_nonneg.mpr hr'.le) ?_ n
    simpa only [Real.exp_neg, inv_inv] using inv_anti₀ (Real.exp_pos _) hr

end OAI.NumberTheory.Transcendence
