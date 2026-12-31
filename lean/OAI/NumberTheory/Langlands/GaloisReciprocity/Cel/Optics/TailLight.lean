module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Optics.Glint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelDefs
import OAI.NumberTheory.Langlands.Beta
import OAI.NumberTheory.Langlands.PrimeSummable
import OAI.Analysis.Langlands.AngularFourierInversion
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Limits on exponential tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open MeasureTheory Set Function Filter Topology
open Complex
open scoped Classical Real ENNReal NNReal ContDiff ComplexConjugate

namespace Optics

open Analysis.Langlands

open ArithmeticIntersections

variable {S : Set Nat.Primes}


lemma spectral_limit {μ : Measure ℝ} (ht : Tail μ) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n => ∫ t, angFT (streak z n) t ∂μ) atTop (𝓝 (glint μ z)) :=
  tendsto_integral_of_dominated_convergence _
    (fun _ => (continuous_angFT _).aestronglyMeasurable)
    ((glint_off ht hz.ne').2.norm.const_mul 2)
    (fun n => ae_of_all _ (streak_ft_bound hz n))
    (ae_of_all _ (streak_ft_limit hz))

def fringe (S) (b : ℝ → ℂ) (z : ℂ) :=
  ∫ x, ray z x * horizon x * b x ∂betaMeasure S

lemma sky_dom {f : ℝ → ℂ} {z : ℂ} {r : ℝ} (hz : -z.re ≤ r) (hf : ∀ x ≤ ledge, f x = 0)
    (hb : ∀ x, ‖f x‖ ≤ Real.exp (-z.re*x) * 2)
    {b : ℝ → ℂ} (h : ∀ x, ‖b x‖ ≤ 1) (x : ℝ) (hx : 0 < x) :
    ‖(f x : ℂ) * b x‖ ≤ (x * Real.exp (r*x)) * 2 / ledge := by
  rcases le_total x ledge with l|l
  · rw [hf _ l,zero_mul,norm_zero]
    have := ledge_pos
    positivity
  rw [norm_mul]
  apply ((mul_le_of_le_one_right (norm_nonneg _) (h x)).trans (hb x)).trans
  rw [le_div_iff₀ ledge_pos,mul_comm _ ledge,← mul_assoc]
  gcongr

lemma beta_limit (hs : S.Finite) {b : ℝ → ℂ} (hm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1)
    {z : ℂ} (hz : -z.re < 1/2) :
    AnalyticAt ℂ (fringe S b) z ∧
    Tendsto (fun n => ∫ x, streak z n x * b x ∂betaMeasure S) atTop (𝓝 (fringe S b z)) := by
  obtain ⟨r,hz',hr⟩ := exists_between hz
  have u : {w : ℂ | -w.re < r} ∈ 𝓝 z :=
    continuous_re.neg.continuousAt.eventually_lt continuousAt_const hz'
  have d := ((beta_x hs hr).mul_const 2).div_const ledge
  have := ho_smooth.continuous
  constructor
  · refine (analytic_integral (F := fun w x => ray w x * horizon x * b x) u
      (fun w => (by unfold ray; fun_prop)) d ?_).2
    filter_upwards [betaMeasure_ae_pos S] with x hx w (hw : -w.re < r)
    refine ⟨by unfold ray; fun_prop, sky_dom hw.le (f := fun y => ray w y * horizon y)
      (fun y h => by rw [ho_low h, mul_zero]) ?_ hb x hx⟩
    intro y
    rw [norm_mul,norm_ray]
    gcongr; linarith [ho_norm y]
  · exact tendsto_integral_of_dominated_convergence _
      (fun n => ((streak_smooth z n).continuous.measurable.mul hm).aestronglyMeasurable) d
      (fun n => (betaMeasure_ae_pos S).mono fun x hx => sky_dom hz'.le
        (streak_low z n) (streak_bound z n) hb x hx)
      (ae_of_all _ fun x => (streak_limit z x).mul_const _)

variable (S) (c : Nat.Primes × ℕ+ → ℂ)

def strokes (f : ℝ → ℂ) (q : Nat.Primes × ℕ+) : ℂ :=
  if q.1 ∈ S then 0 else primeWeight q * (c q * f (primeTime q))

lemma kernel_limit (h : ∀ q, ‖c q‖ ≤ 1) {z w : ℂ} (hz : 1/2 < z.re)
    (lim : Tendsto (fun n => timeKernel S 0 c (streak z n)) atTop (𝓝 w)) :
    HasSum (strokes S c (ray z)) (-w) := by
  have t q : Tendsto (fun n => strokes S c (streak z n) q)
      atTop (𝓝 (strokes S c (ray z) q)) := by
    unfold strokes
    split
    · exact tendsto_const_nhds
    · have e := streak_limit z (primeTime q)
      rw [ho_high (log_two_le_primeTime q), mul_one] at e
      exact (e.const_mul _).const_mul _
  have dom n q : ‖strokes S c (streak z n) q‖ ≤
      (primeWeight q * Real.exp (-z.re * primeTime q)) * 2 := by
    have hw := primeWeight_pos q
    unfold strokes
    split
    · rw [norm_zero]; positivity
    · rw [norm_mul,Complex.norm_of_nonneg hw.le,norm_mul,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hw.le
      exact (mul_le_of_le_one_left (norm_nonneg _) (h q)).trans (streak_bound ..)
  have m := (summable_primeWeight_exp hz).mul_right 2
  have k : Summable (strokes S c (ray z)) :=
    m.of_norm_bounded (fun q => le_of_tendsto (t q).norm (Eventually.of_forall (dom · q)))
  have eq n : -(timeKernel S 0 c (streak z n)) = ∑' q, strokes S c (streak z n) q := by
    have zero q := streak_low z n _ ((neg_nonpos.mpr (primeTime_pos q).le).trans ledge_pos.le)
    simp [timeKernel,zero,strokes]
  have e := tendsto_nhds_unique (lim.neg.congr eq)
    (tendsto_tsum_of_dominated_convergence m t (Eventually.of_forall dom))
  rw [e]
  exact k.hasSum

lemma stroke_series (q) (s : ℂ) :
    strokes S c (ray (s-1/2)) q = if q.1 ∈ S then 0 else
      Real.log (q.1.val : ℝ) * c q * (q.1.val : ℂ) ^ (-(q.2.val : ℂ) * s) := by
  have p : 0 < q.1.val := q.1.property.pos
  have a : log (q.1.val : ℂ) = logPrime q.1 := by
    rw [logPrime,ofReal_log (by positivity)]
    congr
  unfold strokes
  split
  · rfl
  rw [cpow_def_of_ne_zero (by exact_mod_cast p.ne'),a,primeWeight,ray]
  push_cast
  rw [show (logPrime q.1 : ℂ) * (-↑q.2.val * s) =
    -↑(primeTime q)/2 + -(s-1/2) * ↑(primeTime q) by unfold primeTime; push_cast; ring,
    exp_add]
  rw [a]
  ring

end Optics

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
