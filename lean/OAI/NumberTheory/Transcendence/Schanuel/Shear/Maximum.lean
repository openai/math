module

public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Switch

/-!
## Global constants and scales for the two-temperature estimate

`ThermalSystem.peak` is a constant ultimately used uniformly in k > 1.
It is made canonical to keep track of dependencies; its numerical
value isn't important.

Use raw (cell) units throughout the calculations up to the final
rescaling. Notation:

* k > 1 and temperature parameter a ≥ 0 are fixed.
* L = √(log k), the factor to convert raw distances to stage units.
* M = `midFee` is the constant from the scalar ququart estimate.
* `span` is a (short!) horizontal distance.
* For one sample, thermal price exponent t > 0, replication count n;
  n (tkL)² approaches 2. Vertical gap between cloud sites at most 4kt.
* The square root e^(−ak/2) of the gate coefficient is subjected
  to a further score penalty akt/2 on off-diagonal transitions.
  Thus the midpoint gain before hub transport is bounded by
  n M (4kt)² exp(−a/(8M)) / span.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Tensor Tensor.Flat ExteriorCost PeriodRelations.Score Presentation
open Filter Topology
open scoped Classical

namespace Shear

def midFee : ℝ := if h : MidpointBound then Exists.choose h else 1

theorem midFee_pos : 0 < midFee := by
  unfold midFee
  split
  · rename_i h; exact (Exists.choose_spec h).1
  · exact zero_lt_one

theorem tap_estimate (mp : MidpointBound) {v : Profile} (ht : v.Tight) (hc : Conic v)
    {X : Type} [Fintype X] (hX : Fintype.card X = 4)
    {i j : X} (hij : i ≠ j) (side : Side)
    (h y z a : ℝ) (hh : 0 < h) (ha : 0 ≤ a) :
    fee v (tapLayout X side h y z) (tap i j) (tapScore (a * |y-z|)) ≤
      h * Real.log 4 + midFee * (y-z)^2 / h * Real.exp (-a / midFee) := by
  rw [midFee, dite_eq_left mp]
  exact (Exists.choose_spec mp).2 ht hc hX hij side h y z a hh ha

def slack : ℝ := 1 + midFee

theorem slack_one : 1 ≤ slack := le_add_of_nonneg_right midFee_pos.le
theorem slack_pos : 0 < slack := zero_lt_one.trans_le slack_one

end Shear

/-- Uniform constant in the joint gate estimate, in stage units. -/
def ThermalSystem.peak : ℝ := 1024 * Shear.slack

theorem ThermalSystem.one_le_peak : 1 ≤ peak := one_le_mul_of_one_le_of_one_le
  (by norm_num) Shear.slack_one

namespace Shear

def arc (k : ℝ) : ℝ := Real.sqrt (Real.log k)

def span (k a : ℝ) : ℝ :=
  8 * slack * Real.exp (-a / (16*slack)) / arc k

theorem arc_pos {k : ℝ} (hk : 1 < k) : 0 < arc k :=
  Real.sqrt_pos.mpr (Real.log_pos hk)

theorem span_pos {k : ℝ} (hk : 1 < k) (a : ℝ) : 0 < span k a := by
  unfold span
  have := arc_pos hk
  have := slack_pos
  positivity

theorem span_pay {k a : ℝ} (hk : 1 < k) (ha : 0 ≤ a) :
    (128 * span k a) * arc k ≤ ThermalSystem.peak * Real.exp (-a / ThermalSystem.peak) := by
  rw [span, mul_assoc, div_mul_cancel₀ _ (arc_pos hk).ne', ← mul_assoc, ThermalSystem.peak]
  rw [← mul_assoc]
  norm_num
  have := slack_pos
  rw [neg_div, neg_div]
  gcongr
  norm_num

/-- Eventually in the replication limit. -/
structure Good (k a t n : ℝ) : Prop where
  k_gt : 1 < k
  a_nn : 0 ≤ a
  t_pos : 0 < t
  n_nn : 0 ≤ n
  short : 100 * k * t ≤ span k a
  scale : n * t^2 ≤ 4 / (k * arc k)^2

theorem eventually_good {k a : ℝ} (hk : 1 < k) (ha : 0 ≤ a)
    {ι : Type} {t n : ι → ℝ} {l : Filter ι} (ht : ∀ i, 0 < t i) (hn : ∀ i, 0 ≤ n i)
    (ht0 : Tendsto t l (𝓝 0))
    (hw : Tendsto (fun i => (t i)^2 * n i) l (𝓝 (2/(k^2 * Real.log k)))) :
    ∀ᶠ i in l, Good k a (t i) (n i) := by
  have hv : 2/(k^2 * Real.log k) < 4/(k * arc k)^2 := by
    have := zero_lt_one.trans hk
    have := Real.log_pos hk
    rw [mul_pow, arc, Real.sq_sqrt (Real.log_pos hk).le]
    gcongr; norm_num
  have hu : Tendsto (fun i => 100 * k * t i) l (𝓝 0) := by
    simpa using ht0.const_mul (100 * k)
  filter_upwards [hu.eventually (ge_mem_nhds (span_pos hk a)),
    hw.eventually (ge_mem_nhds hv)] with i h1 h2
  exact ⟨hk, ha, ht i, hn i, h1, by rw [mul_comm]; exact h2⟩

namespace Good

variable {k a t n : ℝ} (g : Good k a t n)
include g

lemma k_pos : 0 < k := zero_lt_one.trans g.k_gt

lemma span_pos : 0 < span k a := Shear.span_pos g.k_gt _

lemma t_le_span : t ≤ span k a := by
  calc
    t ≤ 100 * k * t := le_mul_of_one_le_left g.t_pos.le (by linarith [g.k_gt])
    _ ≤ _ := g.short

/-- MidpointBound cost. -/
lemma gain {d : ℝ} (hd : |d| ≤ 4 * k * t) :
    n * (midFee * d^2 / span k a * Real.exp (-(a/8) / midFee)) ≤ span k a := by
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ g.span_pos]
  have ha := g.a_nn
  have ht := g.t_pos
  have hk := g.k_pos
  have hn := g.n_nn
  have hm := midFee_pos
  have hs := slack_pos
  have hw := arc_pos g.k_gt
  have hm' : midFee ≤ slack := by unfold slack; linarith
  have hm2 : midFee ≤ slack ^ 2 := hm'.trans (le_self_pow₀ slack_one (by decide))
  have hd2 : d^2 ≤ (4*k*t)^2 := by rw [← sq_abs d]; gcongr
  calc
    _ ≤ n * (slack^2 * (4*k*t)^2 * Real.exp (-(a/8)/slack)) := by
      apply mul_le_mul_of_nonneg_left _ hn
      apply mul_le_mul (mul_le_mul hm2 hd2 (by positivity) (by positivity)) _
        (by positivity) (by positivity)
      rw [neg_div, neg_div]
      gcongr
    _ = n * t^2 * (slack^2 * (4*k)^2 * Real.exp (-(a/8)/slack)) := by ring
    _ ≤ 4 / (k * arc k)^2 * (slack^2 * (4*k)^2 * Real.exp (-(a/8)/slack)) :=
      mul_le_mul_of_nonneg_right g.scale (by positivity)
    _ = _ := by
      rw [show -(a/8)/slack = -a/(16*slack) + -a/(16*slack) by ring, Real.exp_add, span]
      field_simp
      ring

/-- Small moment parameter at half the penalty exponent. -/
lemma variance :
    n * (t * Real.exp (-(a*k)/2))^2 ≤ (span k a)^2 := by
  have h := g.scale
  have ha := g.a_nn
  have hk := g.k_pos
  have hs := slack_pos
  have hw := arc_pos g.k_gt
  rw [mul_pow, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
  rw [show (4:ℝ) = 2^2 by norm_num, ← div_pow, ← mul_pow]
  gcongr ?_^2
  rw [span, ← div_div, div_mul_eq_mul_div]
  have hc : 2/k ≤ 8 * slack := by
    calc
      (2:ℝ)/k ≤ 2 := div_le_self (by norm_num) g.k_gt.le
      _ ≤ _ := by linarith [slack_one]
  rw [neg_div, neg_div]
  gcongr (?_ * Real.exp (-(?_ / ?_))) / arc k
  · exact le_mul_of_one_le_right ha g.k_gt.le
  · linarith [slack_one]

end Good
end Shear
end OAI.NumberTheory.Transcendence.Schanuel
