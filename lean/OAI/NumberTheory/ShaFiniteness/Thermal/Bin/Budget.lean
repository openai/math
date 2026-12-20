module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Probe

/-!
## The multiscale budget
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped BigOperators

/-- We telescope along this many dyadic scales to reach below 1/N. -/
@[money_unfold] def steps (p : Param) : ℕ := ⌈p.P ^ 110⌉₊

abbrev Scales (p : Param) := Fin (steps p + 1)

@[money_unfold] def scale (n : ℕ) : ℝ := (1/2)^n

lemma scale_pos (n : ℕ) : 0 < scale n := pow_pos (by norm_num) _

lemma scale_anti : Antitone scale :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma scale_zero : scale 0 = 1 := pow_zero _

lemma scale_succ (n : ℕ) : 2 * scale (n+1) = scale n := by
  rw [scale, pow_succ, scale]; ring

lemma scale_le (n : ℕ) : scale n ≤ 1 := (scale_anti n.zero_le).trans_eq scale_zero

namespace Lab
universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  (X Y P : Lab p ι L)

/-- The budget inequality: average normalized thermal increment
and auxiliary guessing budget. -/
def Pays (t : ℝ) (I : Seg L) : Prop :=
  (𝔼 n : Scales p,
    ((X.kick (t * scale n) P).game.value I - X.game.value I) / (t * scale n)^2)
    + Y.game.value I / N ι ^ θ p <
  (1/2 + 3*δ p) * X.game.value I

variable {X Y P} {t : ℝ} {I : Seg L}

lemma Pays.move (h : X.Pays Y P t I) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    (X.move r c).Pays (Y.move r c) P t I := by
  unfold Pays at *
  have hv (Z : Lab p ι L) := (Z.rebase r hc).value I
  simp_rw [move_kick, hv, ← mul_sub, mul_div_assoc, ← Finset.mul_expect, ← mul_add]
  exact (mul_lt_mul_of_pos_left h hc).trans_eq (mul_left_comm ..)

variable [Nonempty ι]

lemma Pays.pos (h : X.Pays Y P t I) : 0 < X.game.value I := by
  by_contra! hn
  unfold Pays at h
  simp only [le_antisymm hn (X.game.value_nn _), sub_zero, mul_zero] at h
  exact h.not_ge (add_nonneg
    (avg_nn fun _ => div_nonneg (Game.value_nn ..) (sq_nonneg _))
    (div_nonneg (Game.value_nn ..) (rpow_nonneg (N_pos _).le _)))

lemma Pays.split (h : X.Pays Y P t I) {z x} (ho : X.game.Opt I z x) :
    X.Pays Y P t (I.left ho.mem) ∨ X.Pays Y P t (I.right ho.mem) := by
  unfold Pays at *
  by_contra! hn
  have b := add_le_add hn.1 hn.2
  rw [← mul_add, ho.value_split, add_add_add_comm, ← Finset.expect_add_distrib, ← add_div] at b
  refine h.not_ge (b.trans (add_le_add (avg_le fun n => ?_) ?_))
  · rw [← add_div, sub_add_sub_comm, ho.value_split]
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      ((kick X _ P).game.budget.split _ ho.mem) _) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (Y.game.budget.split _ ho.mem) (rpow_nonneg (N_pos _).le _)

end Lab

lemma small_exp {p : Param} {s : ℝ} (hs : 0 < s) (hs' : s ≤ δ p) :
    exp ((1/2 + δ p) * s^2) ≤ 1 + (1/2 + 2*δ p) * s^2 := by
  have := δ_pos p
  have h : (1/2 + δ p) * s^2 < 1 := by money
  refine (exp_bound_div_one_sub_of_interval (by positivity) h).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr h)]
  have b : (1/2 + 2*δ p) * (1/2 + δ p) * s^2 ≤ δ p := by money
  linear_combination s ^ 2 * b

end OAI.NumberTheory.ShaFiniteness.Thermal
