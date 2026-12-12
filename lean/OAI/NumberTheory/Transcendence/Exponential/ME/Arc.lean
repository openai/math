module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Rank
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
import OAI.NumberTheory.Transcendence.Exponential.ME.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.AbsMax

/-!
# Arc estimate

For the propagation in the Tate case we need to save from small
values on an "arc", without paying too much for the order at 0
(when estimating the leading coefficient there).

Here we give a shortcut via a little circle rather than an arc,
using only the maximum modulus principle. Conceptually, the harmonic
measure (from 0) on this circle is large enough: ≥ radius/(2 ×
distance of centre). We use an explicit barrier rather than measure
theory.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Metric PowerSeries
open scoped Topology

lemma exists_div_power {s : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f s) (hs : 0 ∈ s) {n : ℕ} (hn : n ≤ analyticOrderAt f 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g s ∧ (∀ z, f z = z ^ n * g z) ∧
      coeff n (taylorSeries 0 f) = g 0 := by
  obtain ⟨g, ha, hg⟩ := (hf _ hs).exists_eq_sum_add_pow_mul n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf _ hs)] at hn
  have he z : f z = z ^ n * g z := by
    rw [hg, Finset.sum_eq_zero, zero_add, smul_eq_mul]
    exact fun i hi => by rw [hn i (Finset.mem_range.mp hi), smul_zero]
  refine ⟨g, ?_, he, ?_⟩
  · intro z hz
    by_cases hz0 : z = 0
    · rwa [hz0]
    have hd : AnalyticAt ℂ (fun w => f w / w ^ n) z :=
      (hf z hz).div (analyticAt_id.pow _) (pow_ne_zero _ hz0)
    apply hd.congr
    filter_upwards [eventually_ne_nhds hz0] with w hw
    rw [he, mul_div_cancel_left₀ _ (pow_ne_zero _ hw)]
  · have : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
    rw [funext he, taylorSeries_fun_mul (this.fun_pow n) ha, taylorSeries_fun_pow this]
    simpa using coeff_X_pow_mul (taylorSeries 0 g) n 0

private lemma re_kernel_nonpos {a z : ℂ} (h : ‖a‖ ≤ ‖z‖) :
    ((a+z) / (a-z)).re ≤ 0 := by
  rw [Complex.div_re, ← add_div]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (Complex.normSq_nonneg _)
  have h' := pow_le_pow_left₀ (norm_nonneg a) h 2
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply] at h'
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  linarith

private lemma re_kernel_le (a z : ℂ) (hn : a - z ≠ 0) :
    ((a+z) / (a-z)).re ≤ 2 * ‖a‖ / ‖a-z‖ := by
  rw [show (a+z)/(a-z) = 2*a/(a-z)-1 from by field_simp; ring,
    Complex.sub_re, Complex.one_re]
  grw [sub_le_self _ zero_le_one, Complex.re_le_norm]
  simp

/-- Bound the leading coefficient using a global upper bound on an
outer circle and an improved bound on another circle, off-centre.
The saving in the log is proportional to the radius of the latter circle. -/
lemma arc {a : ℂ} {R r A B : ℝ} (hr : 0 < r) (hr' : r < ‖a‖) (ha : ‖a‖ ≤ R)
    (hB : 0 ≤ B) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    {n : ℕ} (hn : n ≤ analyticOrderAt f 0)
    (hOuter : ∀ z, ‖z‖ = R → ‖f z‖ ≤ ‖z‖ ^ n * Real.exp A)
    (hInner : ∀ z, ‖a-z‖ = r → ‖f z‖ ≤ ‖z‖ ^ n * Real.exp (A - B * (2 * ‖a‖ / r))) :
    ‖coeff n (taylorSeries 0 f)‖ ≤ Real.exp (A - B) := by
  have ha0 := hr.trans hr'
  have hR := ha0.trans_le ha
  obtain ⟨g, hg, he, hc⟩ := exists_div_power hf (mem_closedBall_self hR.le) hn
  let F z := g z * Complex.exp (B * ((a+z)/(a-z)))
  let s := closedBall 0 R \ ball a r
  have hs : IsClosed s := isClosed_closedBall.sdiff isOpen_ball
  have mem (z) : z ∈ s ↔ ‖z‖ ≤ R ∧ r ≤ ‖a-z‖ := by
    simp [s, norm_sub_rev, dist_eq_norm]
  have interior_mem (z) (ho : ‖z‖ < R) (hi : r < ‖a-z‖) : z ∈ interior s := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [continuous_norm.continuousAt.eventually_le_const ho,
      (continuousAt_const.sub (continuousAt_id' z)).norm.eventually_const_le hi]
      with w ho hi using (mem w).mpr ⟨ho, hi⟩
  have hz0 := interior_mem 0 (by simpa) (by simpa)
  have hfa : AnalyticOnNhd ℂ F s := by
    intro z hz
    have hz' : a - z ≠ 0 := norm_pos_iff.mp (hr.trans_le ((mem z).mp hz).2)
    exact (hg z hz.1).mul (analyticAt_const.mul
      ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) hz')).cexp
  have nf (z) : ‖F z‖ = ‖g z‖ * Real.exp (B * ((a+z)/(a-z)).re) := by
    simp [F, Complex.norm_exp]
  rw [hc, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  have nf0 : ‖F 0‖ = ‖g 0‖ * Real.exp B := by
    simp [nf, norm_pos_iff.mp ha0]
  rw [← nf0]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (hU := isBounded_closedBall.subset (Set.sdiff_subset : s ⊆ _))
    (hd := .mk hfa.differentiableOn (by rw [hs.closure_eq]; exact hfa.continuousOn))
    (hz := subset_closure (interior_subset hz0))
  intro z hz
  have hz' := (mem z).mp (hs.frontier_subset hz)
  have hnz : z ≠ 0 := fun h => hz.2 (h.symm ▸ hz0)
  rw [nf, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  apply (mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.mpr hnz) n)).mp
  rw [show ‖z‖ ^ n * ‖g z‖ = ‖f z‖ by rw [he, norm_mul, norm_pow]]
  rcases hz'.1.eq_or_lt with ho | ho
  · apply (hOuter z ho).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp, le_sub_iff_add_le, add_le_iff_nonpos_right]
    exact mul_nonpos_of_nonneg_of_nonpos hB (re_kernel_nonpos (ho.symm ▸ ha))
  · have hi : ‖a - z‖ = r := by
      exact le_antisymm (not_lt.mp fun h => hz.2 (interior_mem z ho h)) hz'.2
    apply (hInner z hi).trans
    gcongr
    simpa only [hi] using re_kernel_le a z (norm_pos_iff.mp (hr.trans_le hz'.2))

private lemma pow_loss {x t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hx : 1 - t ≤ x) (n : ℕ) :
    Real.exp (-2 * n * t) ≤ x ^ n := by
  rw [show (-2 : ℝ) * n * t = n * (-(2*t)) by ring, Real.exp_nat_mul]
  gcongr
  apply le_trans _ hx
  rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by linarith)]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [← one_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- Vanishing order from smallness on a circle near 1, with
explicit dependence on its depth y. -/
lemma arc_vanishing {f : ℂ → ℂ} {y G : ℝ} (hy : 0 < y) (hy' : y ≤ 1/8)
    (hG : 0 < G) (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hi : ∀ n, ∃ a : ℤ, coeff n (taylorSeries 0 f) = a)
    (hOuter : ∀ z, ‖z‖ = 1 - y^2 → ‖f z‖ ≤ Real.exp G)
    (hInner : ∀ z, ‖(1 - y : ℂ) - z‖ = y/2 → ‖f z‖ ≤ Real.exp (-32 * G/y))
    (N : ℕ) (hN : N * y^2 ≤ G) :
    ↑N ≤ analyticOrderAt f 0 := by
  have h0 := hf 0 (by simp)
  rw [natCast_le_analyticOrderAt_iff_coeff_taylorSeries h0]
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn' : n ≤ analyticOrderAt f 0 :=
      (natCast_le_analyticOrderAt_iff_coeff_taylorSeries h0 n).mpr
        fun i h => ih i h (h.trans hn)
    have hnG : n * y^2 ≤ G :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn.le) (sq_nonneg y)).trans hN
    suffices h : ‖coeff n (taylorSeries 0 f)‖ ≤ Real.exp (3*G - 4*G) by
      obtain ⟨a, ha⟩ := hi n
      rw [ha, Complex.norm_intCast] at h
      have : a = 0 := Int.abs_lt_one_iff.mp
        (by exact_mod_cast h.trans_lt (Real.exp_lt_one_iff.mpr (by linarith)))
      simp [ha, this]
    have ha : ‖(1-y : ℂ)‖ = 1-y := by
      simpa using Complex.norm_of_nonneg (show 0 ≤ 1-y by linarith)
    refine arc (a := 1-y) (r := y/2) (R := 1-y^2) (by positivity)
      (by rw [ha]; linarith) (by rw [ha]; nlinarith) (by positivity)
      (hf.mono (closedBall_subset_ball (by nlinarith))) hn' ?_ ?_
    · intro z hz
      grw [hOuter z hz, ← pow_loss (sq_nonneg y) (by nlinarith) hz.ge]
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    · intro z hz
      have hl : 1 - 2*y ≤ ‖z‖ := by
        linarith [norm_sub_norm_le (1 - y : ℂ) z]
      grw [hInner z hz, ← pow_loss (by positivity) (by linarith) hl]
      rw [← Real.exp_add, Real.exp_le_exp, ha]
      field_simp
      nlinarith

/-! ## Tate cusp propagation -/

open Complex
open scoped Real

private lemma inner_circle {y : ℝ} {q : ℂ} (hy : 0 < y) (hy' : y ≤ 1/8)
    (hq : ‖1 - y - q‖ = y/2) :
    ∃ z : ℂ, 0 < z.im ∧ ‖z‖ ≤ 20/y ∧ ‖exp (2*π*I*z)‖ ≤ Real.exp (-1/y) ∧
      exp (2*π*I*(-1/z)) = q := by
  have ha : ‖(1-y : ℂ)‖ = 1-y := by
    simpa using Complex.norm_of_nonneg (show 0 ≤ 1-y by linarith)
  have hq0 : 0 < ‖q‖ := by linarith [norm_sub_norm_le (1-y : ℂ) q]
  have hr : (log q).re ≤ -y/2 := by
    have := norm_sub_norm_le q (1-y)
    rw [norm_sub_rev q, hq, ha] at this
    rw [log_re]
    linarith [Real.log_le_sub_one_of_pos hq0]
  have hl : y/2 ≤ ‖log q‖ := by linarith [(abs_le.mp (abs_re_le_norm (log q))).1]
  have hl0 := (half_pos hy).trans_le hl
  have hx : ‖q - 1‖ ≤ y/2 + y := by
    rw [norm_sub_rev, ← hq]
    simpa [abs_of_pos hy, show 1 - y - q + y = 1 - q by ring] using norm_add_le (1 - y - q) (y : ℂ)
  have hu : ‖log q‖ ≤ 3*y := by
    have := norm_log_one_add_half_le_self (z := q-1) (by linarith)
    rw [add_sub_cancel] at this
    linarith
  let z := -(2*π*I) / log q
  have hz : 1/(4*y) ≤ z.im := by
    have : z.im = 2 * π * (-(log q).re) / ‖log q‖^2 := by
      simp [z, Complex.div_im, normSq_eq_norm_sq]
    rw [this]
    calc
      _ ≤ 2 * 3 * (y/2) / (3*y)^2 := by field_simp; norm_num
      _ ≤ _ := by
        have hr0 : 0 ≤ -(log q).re := by linarith
        gcongr <;> linarith [Real.pi_gt_three]
  refine ⟨z, lt_of_lt_of_le (by positivity) hz, ?_, ?_, ?_⟩
  · unfold z
    rw [norm_div, norm_neg, norm_mul, norm_mul, norm_I, norm_ofNat, mul_one,
      Complex.norm_of_nonneg Real.pi_pos.le]
    grw [Real.pi_lt_four, ← hl]
    field_simp
    norm_num
  · rw [norm_exp, Real.exp_le_exp]
    have : (2*π*I*z).re = -(2*π*z.im) := by simp
    rw [this, neg_div, neg_le_neg_iff]
    grw [← hz, ← Real.pi_gt_three]
    field_simp
    norm_num
  · have : 2*π*I*(-1/z) = log q := by unfold z; field_simp [I_ne_zero, Real.pi_ne_zero]
    rw [this, exp_log (norm_pos_iff.mp hq0)]

namespace Param

def y (p : Param) := (p.depth : ℝ)⁻¹

/-- Numerical conditions sufficient for Tate propagation. -/
structure ArcConditions (p : Param) (G : ℝ) : Prop where
  y_pos : 0 < p.y
  y_le : p.y ≤ 1/8
  pos : 0 < G
  order : (↑(p.depth ^ 2 * p.k : ℕ)) * p.y^2 ≤ G
  outer :
    (p.d * (p.d * (p.k : ℝ))) *
      (Real.exp ((p.1 : ℝ)^2 * p.k) *
        (10^6 / (p.y^2)^7) ^ (12*p.k + total p.d)) ≤ Real.exp G
  inner :
    (20/p.y) ^ (12*p.k) * Real.exp (-((p.1 : ℝ)^43 * p.k)) ≤
      Real.exp (-32 * G / p.y)

end Param

lemma obstruction_tate (rank : Rank)
    (h : ∀ᶠ p : Param in large, ∃ G, p.ArcConditions G) :
    Obstruction (1/(2*π*I)) := by
  refine ⟨1, one_pos, (fun z => 20 * (↑(z^40 : ℕ) : ℝ)), ?_⟩
  filter_upwards [rank.vanishing, h] with p hv hac
  obtain ⟨G, ac⟩ := hac
  intro P hd
  refine hd.nz (hv P fun r hr => ?_)
  refine arc_vanishing ac.y_pos ac.y_le ac.pos
    (fun q hq => P.analyticAt_testCusp _ _ _ (by simpa using hq)) ?_ ?_ ?_ _ ac.order
  · intro n
    simpa using P.exists_int_coeff_taylorSeries_testCusp r 1 0 n
  · intro q hq
    apply (P.norm_testCusp_le _ (hd.coefficients _ hr) hq.le
      (sub_lt_self _ (pow_pos ac.y_pos 2)) le_rfl (by simp) (by simp)).trans
    simpa using ac.outer
  · intro q hq
    obtain ⟨z, hz, hzn, hq', he⟩ := inner_circle ac.y_pos ac.y_le hq
    rw [← he, rank.inversion _ _ _ hz, norm_mul, norm_pow]
    apply le_trans _ ac.inner
    have := ac.y_pos
    gcongr
    exact hd.small r hr _ z (by simpa [Param.y] using hq')
      (by simpa [Param.y, Param.depth] using hzn)

end OAI.NumberTheory.Transcendence.Exponential.ME
