/-
This extends the cusp comparison argument for thermal activation in
*Arithmetic estimates* §F and *p-adic Schanuel* appendix.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.SquareLattice

/-!
# Square lattice pin
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena Filter
open scoped unitInterval NNReal Topology

namespace CuspComparison
open ThetaGates
open OAI.Analysis.Harmonic (circleMeasure)
open scoped OAI.Analysis.Harmonic

private lemma dd (x y : ℂ) (k : ℝ) :
    dist (x / (√k:ℝ)) (y / (√k:ℝ)) = dist x y / √k := by
  rw [dist_eq_norm, ← sub_div, norm_div, dist_eq_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private lemma rescale {k : ℝ} (hk : 1 ≤ k) {x : ℂ} {f : ℂ → ℂ} {b : Circle → ℂ}
    {s : Set Circle} {j : Circle → Plane ℤ}
    (center : f 0 = (√k:ℝ)* x) (hol : DifferentiableOn ℂ f (Metric.ball 0 1))
    (rad : ∀ᵐ ζ ∂circleMeasure, Radial f ζ (b ζ))
    (last : ∀ ζ ∈ s, dist (b ζ) (knotPoint UpperHalfPlane.I 0 (j ζ)) ≤ holeRadius 2 k) :
    AtQuery k x f b s j := by
  have r : 1 ≤ √k := Real.one_le_sqrt.mpr hk
  have e : ((√k : ℝ):ℂ) * x / (√k : ℝ) = x := mul_div_cancel_left₀ _ (by
    exact_mod_cast (by positivity : √k ≠ 0))
  refine ⟨by simpa [center] using e, hol.div_const _, rad.mono fun _ h =>
    Tendsto.div_const h _, ?_, ?_⟩
  · intro ζ m
    rw [Function.comp_apply,nodeAt,dd]
    exact ⟨div_le_div_of_nonneg_right (last _ m) (Real.sqrt_nonneg _),
      div_le_self (by positivity) r⟩
  · intro ζ
    rw [Function.comp_apply]
    nth_rw 1 [← e]
    rw [dd,mul_div_cancel₀ _ (by positivity)]

theorem LatticeScaling.proof : LatticeScaling where
  bound k h := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
  truncated hk _ v i := rescale hk (congrFun v.center i)
    (differentiableOn_pi.mp v.holo i)
    (v.trace.radial.mono fun _ h => tendsto_pi_nhds.mp h i)
    (fun _ h => v.success _ h i)
  adrift hk _ _ _ _ c h r e := rescale hk c h r (fun _ _ => e _)
  gap {k} hk := by
    refine ⟨by positivity,?_,?_⟩
    · rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity), neg_mul, Real.exp_neg,
        ← div_eq_mul_inv, div_lt_one (by positivity)]
      linarith [Real.add_one_le_exp (2*k)]
    · intro i j ne
      rw [nodeAt,nodeAt,dd,div_le_div_iff_of_pos_right (by positivity)]
      rw [dist_eq_norm]
      obtain ⟨w,e⟩ := Function.ne_iff.mp ne
      have hn : (1 : ℝ) ≤ |(i w:ℝ) - (j w:ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr e)
      cases w
      · refine le_trans ?_ (Complex.abs_re_le_norm _)
        simpa [knotPoint,Z,inc] using hn
      · refine le_trans ?_ (Complex.abs_im_le_norm _)
        simpa [knotPoint,Z,inc] using hn

end CuspComparison
end OAI.NumberTheory.Transcendence.PeriodBounds
