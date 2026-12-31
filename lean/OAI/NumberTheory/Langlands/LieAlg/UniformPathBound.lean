module

public import OAI.Analysis.Langlands.AgeBasic
public import OAI.NumberTheory.Langlands.TimeGroup.LogTail
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A uniform bound along exponential paths

For a matrix Lie group, `bound_exp_of_paths` turns a family of bounds,
one for each Lie algebra direction, into a single bound in terms of the
Lie algebra norm. The proof uses the Trotter product formula.
-/

public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.LieAlg

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]

theorem tendsto_trotter (X Y : LieAlg G) :
    Tendsto (fun n : ℕ => (exp ((n : ℝ)⁻¹ • X) * exp ((n : ℝ)⁻¹ • Y)) ^ n)
      atTop (𝓝 (exp (X + Y))) := by
  have hn : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
  have e := hasFDerivAt_bch.lim (X,Y) hn
  simp at e
  have t (Z : LieAlg G) : Tendsto (fun n : ℕ => exp ((n : ℝ)⁻¹ • Z)) atTop (𝓝 1) := by
    refine tendsto_exp_zero.comp (f := fun n : ℕ => (n : ℝ)⁻¹ • Z) ?_
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul_const Z)
  have tt := (t X).mul (t Y)
  rw [one_mul] at tt
  refine ((continuous_exp.tendsto _).comp e).congr' ?_
  filter_upwards [tt.eventually eventually_exp_log] with n h
  rw [Function.comp_apply, Nat.cast_smul_eq_nsmul, exp_nsmul, h]

variable {ι : Type*} {d : ι → G → ℝ}

private def Line (d : ι → G → ℝ) (X : LieAlg G) (B : ℝ) : Prop :=
  ∀ᶠ t : ℝ in 𝓝 0, ∀ i, d i (exp (t • X)) ≤ B * |t|

omit [IsMatrixLie G] in
private theorem Line.smul {X : LieAlg G} {B : ℝ} (h : Line d X B) (c : ℝ) :
    Line d (c • X) (B * |c|) := by
  have t : Tendsto (fun t => t * c) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.tendsto (0:ℝ)).mul_const c
  filter_upwards [t.eventually h] with x hx i
  simpa only [mul_smul, abs_mul, mul_right_comm B, ← mul_assoc] using hx i

variable (one : ∀ i, d i 1 = 0)
  (mul : ∀ i x y, d i (x * y) ≤ d i x + d i y)
  (cont : ∀ i, Continuous (d i))

include one

private theorem line_zero : Line d 0 0 := by simp [Line, one]

include mul cont

private theorem add_bound {X Y : LieAlg G} {B C : ℝ}
    (h : Line d X B) (k : Line d Y C) (t : ℝ) (i) :
    d i (exp (t • (X + Y))) ≤ (B + C) * |t| := by
  have p (x : G) (n : ℕ) : d i (x ^ n) ≤ n * d i x := by
    induction n with
    | zero => simp [one]
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (mul ..).trans (by gcongr)
  rw [smul_add]
  refine le_of_tendsto (((cont i).tendsto _).comp (tendsto_trotter _ _)) ?_
  have e : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * t) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul_const t
  filter_upwards [eventually_gt_atTop 0, e.eventually h, e.eventually k] with n hn h1 h2
  rw [Function.comp_apply, ← mul_smul, ← mul_smul]
  refine (p ..).trans ((mul_le_mul_of_nonneg_left
    ((mul ..).trans (add_le_add (h1 i) (h2 i))) (Nat.cast_nonneg n)).trans ?_)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← add_mul, abs_mul, abs_inv, abs_of_pos hn', mul_left_comm (n : ℝ),
    mul_inv_cancel_left₀ hn'.ne']

open Module in
/-- Uniform Lipschitz bound from bounds on one-parameter subgroups. -/
theorem bound_exp_of_paths
    (h : ∀ X : LieAlg G, ∃ B, 0 ≤ B ∧ ∀ i, ∀ t : ℝ, |t| ≤ 1 →
      d i (exp (t • X)) ≤ B * |t|) :
    ∃ B, 0 ≤ B ∧ ∀ i (X : LieAlg G), d i (exp X) ≤ B * ‖X‖ := by
  classical
  let b := finBasis ℝ (LieAlg G)
  choose C nn hC using fun j => h (b j)
  let f j := (b.coord j).toContinuousLinearMap
  refine ⟨∑ j, C j * ‖f j‖, Finset.sum_nonneg fun j _ => mul_nonneg (nn j) (norm_nonneg _), fun i X => ?_⟩
  have l j : Line d (b j) (C j) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with t ht i
    exact hC j i t (by simpa using (Metric.mem_ball.mp ht).le)
  have L s : Line d (∑ j ∈ s, f j X • b j) (∑ j ∈ s, C j * |f j X|) := by
    induction s using Finset.induction_on with
    | empty => simpa using (line_zero one)
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact .of_forall (add_bound one mul cont ((l j).smul _) ih)
  have hx := add_bound one mul cont (L Finset.univ) (line_zero one) 1 i
  have : (∑ j, f j X • b j) = X := b.sum_repr X
  rw [this, add_zero, one_smul, abs_one, add_zero, mul_one] at hx
  rw [Finset.sum_mul]
  refine hx.trans (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((f j).le_opNorm X) (nn j)

end OAI.NumberTheory.Langlands.LieAlg
