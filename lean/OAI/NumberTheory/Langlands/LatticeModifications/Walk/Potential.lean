module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Pressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Charging across a slit

Scalar drift argument for a single scale. Before ±h, compare
the full degree (times conditional victory weight, with target
gap already subtracted) with the restricted harmonic degree.
After ±h, use a debt function (negative distance-to-discharge).
The resulting potential is negative at the root; up to a terminal
correction, it must return to nonnegative by the end of the block.
Its drift is paid by the activity, with small coefficient at early
times; thus this consumes pressure in our scale window.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk
open Node Finset

variable {h : ℕ} {w : Node}

lemma Inside.root (hh : 0 < h) : Inside h .root := by simp [Inside, hh]

lemma Inside.depth (hw : Inside h w) : w.depth < 2*h := by
  have := w.nl_add_nr
  unfold Inside at hw
  omega

lemma depth_exit (hw : ¬Inside h w) : h ≤ w.depth := by
  have := w.nl_add_nr
  have := w.nl_nonneg
  have := w.nr_nonneg
  unfold Inside at hw
  omega

lemma Inside.of_left (hw : Inside h w.left) : Inside h w := by
  simp only [Inside, left_nr, left_nl] at *
  omega

lemma Inside.of_right (hw : Inside h w.right) : Inside h w := by
  simp only [Inside, right_nr, right_nl] at *
  omega

lemma Inside.left_fail (hw : Inside h w) (he : ¬Inside h w.left) : Fail h w.left := by
  simp only [Inside, Fail, left_nr, left_nl] at *
  have e := w.left_nl
  have l : w.left.nl = -(w.left.pos) := by simp [nl]
  omega

lemma Inside.right_win (hw : Inside h w) (he : ¬Inside h w.right) : Win h w.right := by
  simp only [Inside, Win, right_nr, right_nl] at *
  have e := w.right_nr
  have l : w.right.nr = w.right.pos := by simp [nr]
  omega

structure Charge (h t : ℕ) (v f z d : Node → ℝ) : Prop where
  moves : Moves f v
  harmonic : Harmonic z
  fail (w : Node) : Fail h w → d w ≤ -z w
  win (w : Node) : Win h w → d w ≤ f w - z w
  pay (w : Node) : 0 ≤ d w + t * v w
  debt (w : Node) : step d w - d w ≤ 2 * v w
  nonneg (w : Node) : 0 ≤ v w
  decrease (w : Node) : step v w ≤ v w

namespace Charge

private def q (h : ℕ) (w : Node) : ℝ := (w.pos + (h : ℝ)) / (2*h)

private lemma q_moves : Moves (q h) (fun _ => 1 / (2*(h:ℝ))) where
  left w := by unfold q; rw [left_pos]; push_cast; ring
  right w := by unfold q; rw [right_pos]; push_cast; ring

open Classical in
private def score (h : ℕ) (f z d : Node → ℝ) (w : Node) : ℝ :=
  if Inside h w then q h w * f w - z w else d w

variable {t : ℕ} {v f z d : Node → ℝ} (H : Charge h t v f z d) (hh : 0 < h)
include H hh

private lemma drift (w : Node) :
    step (score h f z d) w - score h f z d w ≤ 2 * ramp h w.depth * v w := by
  by_cases hw : Inside h w
  · have s : step (score h f z d) w ≤ step (fun u => q h u * f u - z u) w := by
      apply step_le <;> dsimp only
      · rw [score]
        split
        · exact le_rfl
        next he =>
          have e := hw.left_fail he
          have : q h w.left = 0 := by simp only [q, e.1]; push_cast; ring
          rw [this, zero_mul, zero_sub]
          exact H.fail _ e
      · rw [score]
        split
        · exact le_rfl
        next he =>
          have e := hw.right_win he
          have : q h w.right = 1 := by
            simp only [q, e.1]
            push_cast
            rw [div_eq_one_iff_eq (by positivity)]
            ring
          rw [this, one_mul]
          exact H.win _ e
    apply le_trans (sub_le_sub s le_rfl)
    rw [step_sub, q_moves.step_mul H.moves, H.harmonic w, score, ite_eq_left hw]
    have k : (w.depth+1:ℝ) / (2 * h) ≤ ramp h w.depth := by
      refine le_min ((div_le_one (by positivity)).mpr (by exact_mod_cast hw.depth)) ?_
      gcongr
      linarith
    have k2 : (w.depth+1:ℝ) / (2 * h) ≤ 2 * ramp h w.depth := by
      linarith [ramp_nonneg h w.depth]
    linear_combination mul_le_mul_of_nonneg_right k2 (H.nonneg w)
  · rw [ramp_one (r:=w.depth) hh ((depth_exit hw).trans (by omega)), mul_one]
    have hl := mt Inside.of_left hw
    have hr := mt Inside.of_right hw
    simp only [step, score, ite_eq_right hw, ite_eq_right hl, ite_eq_right hr]
    exact H.debt w

-- Add a correction paying for terminal activity.
private lemma total (ht : 2*h ≤ t) :
    z root - f root / 2 ≤ ∑ r ∈ range t, 4 * ramp h r * ave r v := by
  let B := fun w : Node => (w.depth : ℝ)^2 / t * v w
  let A := fun w => score h f z d w + B w
  have tp : 0 < t := by omega
  have init : A root = f root / 2 - z root := by
    have e : q h root = 1 / 2 := by simp [q]; field_simp
    simp [A, score, Inside.root hh, B, e]; ring
  have term : 0 ≤ ave t A := by
    refine le_ave _ fun w hw => ?_
    have he : ¬ Inside h w := by intro hr; have := hr.depth; omega
    simp only [A, score, ite_eq_right he, B, hw]
    rw [show (t:ℝ)^2 / t = t by field_simp]
    exact H.pay w
  have start : z root - f root / 2 ≤ ave t A - A root := by rw [init]; linarith
  rw [← ave_telescope] at start
  refine start.trans (sum_le_sum fun r hr => ?_)
  rw [← ave_mul]
  refine ave_mono _ fun w hw => ?_
  subst r
  have hr' : w.depth < t := mem_range.mp hr
  have k : ((w.depth:ℝ)+1) / t ≤ ramp h w.depth :=
    le_min ((div_le_one (by positivity)).mpr (by exact_mod_cast hr'))
      (by gcongr; omega)
  have coef : ((w.depth:ℝ)+1)^2 / t - (w.depth:ℝ)^2 / t ≤ 2 * ramp h w.depth := by
    have kt : 0 ≤ 1 / (t:ℝ) := by positivity
    linear_combination 2 * k + kt
  have corr : step B w - B w ≤ 2 * ramp h w.depth * v w := by
    have s : step B w = ((w.depth:ℝ)+1)^2 / t * step v w := by
      simp only [B, step, left_depth, right_depth, Nat.cast_add, Nat.cast_one]
      ring
    rw [s]
    unfold B
    apply le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (H.decrease w) (by positivity)) le_rfl)
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right coef (H.nonneg w)
  unfold A
  rw [step_add]
  linarith [H.drift hh w]

omit H hh in
lemma bound {N m a : ℕ} (H : Charge (radius m a) (blockEnd m a) v f z d)
    (hn : blockEnd m a ≤ N) :
    z root - f root / 2 ≤ 8 * pressure N m a (a+1) v := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pressure_mono m v hn (Nat.le_add_right a 1) H.nonneg) (by norm_num))
  unfold pressure
  rw [mul_sum]
  refine (H.total (radius_pos ..) (blockEnd_ge ..)).trans (sum_le_sum fun r hr => ?_)
  rw [← mul_assoc 8]
  refine mul_le_mul_of_nonneg_right ?_ (le_ave _ fun w _ => H.nonneg w)
  linarith [window_ge m a (mem_range.mp hr)]

end Charge
end OAI.NumberTheory.Langlands.LatticeModifications.Walk
