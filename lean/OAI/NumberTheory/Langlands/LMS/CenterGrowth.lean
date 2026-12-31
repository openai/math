module

public import OAI.NumberTheory.Langlands.LMS.Centered

/-! # Centering and growth of tensor norms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open Filter Topology

variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A B : Row C}

def chainRow (A : Row C) : ℕ → Row C
  | 0 => 1
  | n+1 => chainRow A n * A

def chainPow (x : S A) : (n : ℕ) → S (chainRow A n)
  | 0 => 0
  | n+1 => S.mul (chainPow x n) x

theorem cross_chainPow_left (x : S A) (y : S B) (n : ℕ) :
    S.cross (S.chainPow x n) y = n * S.cross x y := by
  induction n with
  | zero => simp [chainPow]
  | succ n ih =>
    change S.cross (S.mul _ x) _ = _
    rw [cross_mul_left, ih, Nat.cast_succ, add_mul, one_mul]

theorem dist_sq_chainPow (x : S A) (n : ℕ) :
    dist (S.chainPow x n) 0 ^ 2 =
      n * dist x 0 ^ 2 + n * (n - 1 : ℝ) * S.cross x x := by
  induction n with
  | zero => simp [chainPow]
  | succ n ih =>
    change dist (S.mul (S.chainPow x n) x) 0 ^ 2 = _
    rw [dist_mul_zero_sq, ih, cross_chainPow_left, Nat.cast_succ]
    ring

theorem tendsto_dist_chainPow (x : S A) :
    Tendsto (fun n => dist (S.chainPow x n) 0 / n) atTop (𝓝 √(S.cross x x)) := by
  let c := S.cross x x
  have h : Tendsto (fun n : ℕ => c + (dist x 0 ^ 2 - c) / n) atTop (𝓝 (c + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h
  refine h.sqrt.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change √(S.cross x x + (dist x 0 ^ 2 - S.cross x x) / n) = _
  refine Eq.trans (congrArg Real.sqrt ?_) (Real.sqrt_sq (by positivity))
  rw [div_pow, dist_sq_chainPow]
  field_simp
  ring

theorem centered_iff_growth (x : S A) :
    S.Centered x ↔ Tendsto (fun n => dist (S.chainPow x n) 0 / n) atTop (𝓝 0) := by
  rw [centered_iff, ← Real.sqrt_eq_zero (S.cross_nonneg x)]
  exact ⟨fun e => e ▸ S.tendsto_dist_chainPow x, tendsto_nhds_unique (S.tendsto_dist_chainPow x)⟩

end OAI.NumberTheory.Langlands.LMS
