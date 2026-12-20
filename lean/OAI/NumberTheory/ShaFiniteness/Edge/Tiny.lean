module

public import OAI.NumberTheory.ShaFiniteness.Edge.Bound
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Probability.Moments.MGFAnalytic
import OAI.NumberTheory.HeckeWeil.AR.Displ

/-!
# Small-variance errors have small thermal cost
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory Real Filter Topology

private lemma tiny {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : 0 ∈ interior (integrableExpSet id μ)) (hz : ∫ x, x ∂μ = 0)
    {c : ℝ} (hc : ∫ x, x^2 ∂μ < 2*c) :
    ∀ᶠ t in 𝓝 (0:ℝ), Moment μ t (c * t^2) := by
  let f := mgf id μ - fun t => c * t^2
  have hd (n : ℕ) : iteratedDeriv n f 0 =
      (∫ x, x^n ∂μ) - c * ((2:ℕ).descFactorial n * (0:ℝ)^(2-n)) := by
    rw [iteratedDeriv_sub (analyticAt_mgf h).contDiffAt (by fun_prop),
      iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_pow, iteratedDeriv_mgf_zero h]
    rfl
  have hl : IsLocalMax f 0 := by
    apply isLocalMax_of_deriv_deriv_neg
    · rw [← iteratedDeriv_one (f := f), ← iteratedDeriv_succ, hd]
      norm_num [Nat.descFactorial]
      linarith
    · rw [← iteratedDeriv_one, hd]
      simp [hz]
    · exact (analyticAt_mgf h).continuousAt.sub (by fun_prop)
  filter_upwards [hl, mem_interior_iff_mem_nhds.mp h] with t ht hi
  refine ⟨hi, le_trans ?_ (add_one_le_exp _)⟩
  simp only [f, Pi.sub_apply, mgf_zero] at ht
  change mgf id μ t ≤ _
  linarith

variable {X : Type*} [Flags X] {x y : X} {r r' d d' : ℝ}

lemma moment_dil {w t a} (hw : 0 ≤ w) (h : Moment (displ x y) (t*w) a) :
    Moment (displ (dil w x) (dil w y)) t a := by
  rw [displ_scale_dil _ _ hw]
  exact h.spread

variable [LawTheory X]

lemma Bnd.reverse (h : Bnd x y r d) : Moment (displ y x) (-r⁻¹) (d/r) := by
  have hm : Moment (displ x y) (-r⁻¹ * -1) (d/r) := by simpa using h.moment
  simpa only [neg_one_mul, displ_rev] using hm.spread

lemma Bnd.interior (h : Bnd x y r d) (k : Bnd y x r' d') :
    0 ∈ interior (integrableExpSet id (displ x y)) := by
  apply mem_interior_iff_mem_nhds.mpr
  have l : -r'⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr k.pos)
  exact mem_of_superset (Icc_mem_nhds l (inv_pos.mpr h.pos))
    (convex_integrableExpSet.ordConnected.out k.reverse.int h.moment.int)

/-- Two flags of equal mean and distance `≤ s` have thermal cost `≤ s*w²` at
temperature `s`, after rescaling by any sufficiently small nonnegative `w`.
We assume some exponential moments in both directions. -/
lemma Bnd.eventually (h : Bnd x y r d) (k : Bnd y x r' d')
    (hn : rate X = 1) (hl : len x = len y) {s : ℝ} (hs : 0 < s) (hd : dist x y ≤ s) :
    ∀ᶠ w in 𝓝 (0:ℝ), 0 ≤ w → Bnd (dil w x) (dil w y) s (s * w^2) := by
  have : (displ x y).real Set.univ = 1 := (displ_mass x y).trans hn
  have : IsProbabilityMeasure (displ x y) := ⟨by simpa using congrArg ENNReal.ofReal this⟩
  have hz : ∫ t, t ∂displ x y = 0 := by rw [displ_mean, hl, sub_self]
  have hc : ∫ t, t^2 ∂displ x y < 2 * s^2 := by
    rw [displ_second (bt_tight _) (bt_tight _)]
    exact (pow_le_pow_left₀ dist_nonneg hd _).trans_lt (by nlinarith)
  have ht : Tendsto (s⁻¹ * ·) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).tendsto.const_mul s⁻¹
  filter_upwards [ht.eventually (tiny (h.interior k) hz hc)] with w hw hw'
  refine ⟨hs, moment_dil hw' ?_⟩
  rwa [show s * w^2 / s = s^2 * (s⁻¹*w)^2 by field_simp]

end OAI.NumberTheory.ShaFiniteness.Edge
