module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.BandBounds
import Mathlib.Analysis.SumIntegralComparisons


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Circuit Filter JetCost
open scoped OAI.Analysis.Harmonic
open scoped Topology Kronecker

open Finset Disk MeasureTheory

variable {Y : Type*} [Lattice Y] [Book Y]

def insertBit (x y : Y) (t r : ℝ) (n : ℕ) : ℝ :=
  r * ∑ i ∈ range n, (call x y (t * r * i) + call y x (t * r * (i + 1)))

private lemma pair_error {f g : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g)
    (n : ℕ) {B : ℝ} (hfB : f 0 - f n ≤ B) (hgB : g 0 - g n ≤ B) :
    |(∑ i ∈ range n, (f i + g (i+1))) -
      ((∫ s in (0:ℝ)..n, f s) + ∫ s in (0:ℝ)..n, g s)| ≤ B := by
  have h := hf.antitoneOn (Set.Icc 0 (0 + n))
  have k := hg.antitoneOn (Set.Icc 0 (0 + n))
  have H := h.integral_le_sum
  have J := h.sum_le_integral
  have K := k.integral_le_sum
  have L := k.sum_le_integral
  have F := sum_range_sub' (fun i => f i) n
  have G := sum_range_sub' (fun i => g i) n
  simp only [zero_add, sum_sub_distrib, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    at H J K L F G
  rw [sum_add_distrib, abs_sub_le_iff]
  constructor
  · linarith only [hfB, F, J, L]
  · linarith only [hgB, G, K, H]

variable [MetricSpace Y] [Priced Y] {r t : ℝ}

lemma call_integral (x y : Y) (ht : 0 < t) (M : ℝ) :
    (∫ s in 0..M, call x y (t * s)) =
      (tail x y 0 ^ 2 - tail x y (t * M) ^ 2) / (2 * t) := by
  rw [tail_sq_sub, intervalIntegral.integral_comp_mul_left _ ht.ne',
    mul_zero, smul_eq_mul]
  ring

omit [MetricSpace Y] [Priced Y] in
lemma clear_tail {x y : Y} {a : ℝ} (h : Strip x y a) :
    tail x y a = 0 := by
  simpa only [tail_shift_left, zero_add] using tail_zero_of_le h.2

lemma flap_error (x y : Y) (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    |insertBit x y t r n -
      (dist x y ^ 2 - (tail x y (t * r * n) ^ 2 + tail y x (t * r * n) ^ 2)) / (2 * t)| ≤
      r * dist x y := by
  have h := mul_pos ht hr
  have anti (x y : Y) : Antitone (fun s => call x y (t * r * s)) :=
    fun _ _ le => call_anti _ _ (mul_le_mul_of_nonneg_left le h.le)
  have b (x y : Y) : call x y (t * r * 0) - call x y (t * r * n) ≤ dist x y := by
    rw [mul_zero, call_zero, dist_comm]
    exact (sub_le_self _ (call_nonneg ..)).trans (gap_le_dist ..)
  have H := mul_le_mul_of_nonneg_left
    (pair_error (anti x y) (anti y x) n (b x y) (by rw [dist_comm]; apply b)) hr.le
  rw [call_integral _ _ h, call_integral _ _ h,
    ← abs_of_pos hr, ← abs_mul, abs_of_pos hr, mul_sub] at H
  rw [insertBit, dist_sq_tail]
  refine le_of_eq_of_le (congrArg abs (congrArg (Sub.sub _) ?_)) H
  field_simp
  ring

lemma flap_upper (x y : Y) (ht : 0 < t) (hr : 0 < r) (n : ℕ) :
    insertBit x y t r n ≤ dist x y ^ 2 / (2 * t) + r * dist x y := by
  refine (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (flap_error x y ht hr n)).1).trans ?_
  gcongr
  exact sub_le_self _ (by positivity)

lemma flap_clear {x y : Y} (ht : 0 < t) (hr : 0 < r) {n : ℕ} (h : Strip x y (t * r * n)) :
    |insertBit x y t r n - dist x y ^ 2 / (2 * t)| ≤ r * dist x y := by
  simpa only [clear_tail h, clear_tail h.symm, zero_pow two_ne_zero,
    add_zero, sub_zero] using flap_error x y ht hr n

section flag

omit [MetricSpace Y] [Priced Y]

lemma cost_plus (a c y : Y) (t u L x : ℝ) :
    Wing.plus.cost a c y t u L x =
      call (shift c (-L)) y ((t-u) * x) - call a y (t*x) := by
  simp only [Wing.cost, call_shift_left, reduceCtorEq, ↓reduceIte]
  ring_nf

lemma cost_minus (a c y : Y) (t u L x : ℝ) :
    Wing.minus.cost a c y t u L (-x) =
      call y (shift c (-L)) ((t-u) * x) - call y a (t*x) := by
  have h := call_reflect (shift c (-L - u * -x)) y (t * -x)
  have g := call_reflect a y (t * -x)
  rw [vol_shift] at h g
  rw [call_shift_right, show -(t * -x) - (-L - u * -x) = (t-u) * x - -L by ring,
    ← call_shift_right] at h
  rw [show -(t * -x) = t * x by ring] at g
  rw [Wing.cost, ite_eq_left rfl]
  linarith only [h,g]

lemma cost_flap (a c y : Y) (t u L M : ℝ) (k : ℕ+) :
    pitch k M * ∑ d : Wing, ∑ i : Fin k, d.cost a c y t u L (d.edge M i) =
      insertBit (shift c (-L)) y (t-u) (pitch k M) k - insertBit a y t (pitch k M) k := by
  have p (i : Fin k) : Wing.plus.edge M i = pitch k M * i.val := by
    simp [Wing.edge, Wing.offset]
  have m (i : Fin k) : Wing.minus.edge M (Fin.revPerm i) = -(pitch k M * (i.val + 1)) := by
    simp only [Wing.edge, Wing.offset, Fin.revPerm_apply, Fin.val_rev]
    push_cast [Nat.cast_sub (show i.val + 1 ≤ k by exact i.isLt)]
    ring
  rw [wing_sum, ← Equiv.sum_comp Fin.revPerm, insertBit, insertBit,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [p, m, cost_plus, cost_minus, sum_add_distrib, sum_sub_distrib, mul_assoc]
  ring

end flag

/-! ## Paying for a common shift -/

variable {M τ : ℝ}

/-- Quadratic/volume and mesh errors. -/
def dues (M : ℝ) := 24 * M^2 + 8 * M

private lemma cost_point {a c y : Y} {u : ℝ}
    (hτ : 0 < τ) (hs : τ ≤ 1/2) (ht : 0 < t)
    (hM : 0 < M) (hu : |u| ≤ τ * t)
    (hc : dist a c ≤ M * (τ * t)) (hy : Strip a y (t * M))
    {k : ℕ+} (hr : pitch k M ≤ τ ^ 2) :
    2 * (pitch k M * ∑ d : Wing, ∑ i : Fin k,
      d.cost a c y t u (2 * M * (τ * t)) (d.edge M i)) ≤
      (dist y c ^ 2 / (t-u) - dist y a ^ 2 / t)
      + 4 * M * τ * (vol y - vol a)
      + dues M * (τ ^ 2 * t) := by
  have hstep : τ * t ≤ t/2 := by nlinarith
  have htime : t/2 ≤ t-u := by linarith [le_abs_self u]
  have hp : 0 < t-u := by linarith
  let b := shift c (-(2 * M * (τ * t)))
  have he : dist b y + dist a y ≤ 4 * M * t := by
    have db : dist b c = 2 * M * (τ * t) := by
      rw [dist_shift_self, abs_neg, abs_of_pos (by positivity)]
    linarith only [dist_triangle b c y, dist_triangle c a y, dist_comm a c, hc,
      hy.dist_le, db, mul_le_mul_of_nonneg_left hstep hM.le, mul_pos hM ht]
  have shiftErr :
      (dist b y ^ 2 - dist c y ^ 2) / (t-u) ≤
        4 * M * τ * (vol y - vol a) + 24 * M^2 * (τ ^ 2 * t) := by
    rw [div_le_iff₀ hp, dist_shift_sq]
    have g1 := mul_le_mul_of_nonneg_right htime
      (show 0 ≤ 24 * M^2 * (τ ^ 2 * t) by positivity)
    have g2 := mul_le_mul_of_nonneg_left
      (((le_abs_self _).trans (abs_vol_sub_vol a c)).trans hc)
      (show 0 ≤ 4 * M * τ * t by positivity)
    have g : (vol y - vol a) * u ≤ (t * M) * (τ * t) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      gcongr
      exact (abs_vol_sub_vol ..).trans hy.symm.dist_le
    have g3 := mul_le_mul_of_nonneg_left g (show 0 ≤ 4 * M * τ by positivity)
    linarith only [g1, g2, g3]
  have rm := pitch_pos k hM
  have lo := (abs_sub_le_iff.mp (flap_clear ht rm
    (show Strip a y (t * pitch k M * k.val) by rw [mul_assoc, pitch_mul]; exact hy))).2
  have hi := flap_upper b y hp rm k
  rw [cost_flap, dues, dist_comm y c, dist_comm y a]
  have mesh := mul_le_mul hr he (by positivity) (by positivity)
  rw [← div_div] at hi
  linear_combination 2 * hi + 2 * lo + shiftErr + 2 * mesh

variable {J : Type} [Fintype J]

/-- Twice manifest is bounded by the summed perspective-distance increment
plus a quadratic error in the relative step. -/
theorem manifest_le {a c : J → Y} {y : J → Circle → Y} {u : J → ℝ}
    (hτ : 0 < τ) (hs : τ ≤ 1/2) (ht : 0 < t)
    (hM : 0 < M) (hu : ∀ j, |u j| ≤ τ * t)
    (hc : ∀ j, dist (a j) (c j) ≤ M * (τ * t))
    (cont : ∀ j, Continuous (y j))
    (hy : ∀ j z, Strip (a j) (y j z) (t * M))
    (balance : ∑ j, (∫ z, vol (y j z) - vol (a j) ∂OAI.Analysis.Harmonic.circleMeasure) = 0)
    {k : ℕ+} (hr : pitch k M ≤ τ ^ 2) :
    2 * manifest k a c y t M (2 * M * (τ * t)) u ≤
      (∑ j, ∫ z, dist (y j z) (c j) ^ 2 / (t-u j) - dist (y j z) (a j) ^ 2 / t ∂OAI.Analysis.Harmonic.circleMeasure)
      + (Fintype.card J * dues M) * (τ ^ 2 * t) := by
  let f (j : J) (d : Wing) (i : Fin k) (z : Circle) :=
    d.cost (a j) (c j) (y j z) t (u j) (2 * M * (τ * t)) (d.edge M i)
  let g (j : J) (z : Circle) :=
    dist (y j z) (c j) ^ 2 / (t-u j) - dist (y j z) (a j) ^ 2 / t
  let v (j : J) (z : Circle) := vol (y j z) - vol (a j)
  have step (j : J) :
      2 * (pitch k M * ∑ d, ∑ i, ∫ z, f j d i z ∂OAI.Analysis.Harmonic.circleMeasure) ≤
        (∫ z, g j z ∂OAI.Analysis.Harmonic.circleMeasure)
        + 4 * M * τ * (∫ z, v j z ∂OAI.Analysis.Harmonic.circleMeasure)
        + dues M * (τ ^ 2 * t) := by
    have fi (d i) : Integrable (f j d i) OAI.Analysis.Harmonic.circleMeasure := by
      have h : Continuous (f j d i) := by unfold f Wing.cost; fun_prop
      exact h.integrable_of_hasCompactSupport (.of_compactSpace _)
    have fj (d) : Integrable (fun z => ∑ i, f j d i z) OAI.Analysis.Harmonic.circleMeasure :=
      integrable_finsetSum _ fun i _ => fi d i
    have L := ((integrable_finsetSum univ fun d _ => fj d).const_mul (pitch k M)).const_mul 2
    have G : Integrable (g j) OAI.Analysis.Harmonic.circleMeasure := by
      have h : Continuous (g j) := by unfold g; fun_prop
      exact h.integrable_of_hasCompactSupport (.of_compactSpace _)
    have V : Integrable (v j) OAI.Analysis.Harmonic.circleMeasure := by
      have h : Continuous (v j) := by unfold v; fun_prop
      exact h.integrable_of_hasCompactSupport (.of_compactSpace _)
    have R := G.add (V.const_mul (4 * M * τ))
    have H := integral_mono L (R.add (integrable_const (dues M * (τ ^ 2 * t))))
      (fun z => cost_point hτ hs ht hM (hu j) (hc j) (hy j z) hr)
    rw [integral_add' R (integrable_const _), integral_add' G (V.const_mul _),
      integral_const_mul, integral_const_mul, integral_finsetSum _ (fun d _ => fj d),
      integral_const, integral_const_mul] at H
    simpa only [probReal_univ, one_smul,
      integral_finsetSum _ (fun i _ => fi _ i)] using H
  have H := sum_le_sum (s := univ) (fun j _ => step j)
  change ∑ j, (∫ z, v j z ∂OAI.Analysis.Harmonic.circleMeasure) = 0 at balance
  rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum,
    balance, mul_zero, add_zero, sum_const, card_univ, nsmul_eq_mul] at H
  simp only [manifest, Fintype.sum_prod_type]
  rw [sum_comm, mul_assoc (Fintype.card J : ℝ)]
  exact H

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths
