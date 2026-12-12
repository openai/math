module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Growth

/-!
# Evaluation with enlarged local field

Variant needed for nonarchimedean charges in *p-adic Schanuel* §8.
Adapts `Guard.term_le`, `Guard.absolute` and `Guard.op_le` from
`VolumeComparison.Puiseux.Growth`. Same mesh, support and coefficient-budget
condition as there (in particular, the coefficient bounds use
the original place); here allow an arbitrary field at evaluation,
provided the induced absolute values agree on K.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open Arith Real Filter

variable {J K X Y : Type} [Fintype J] [Field K] [Fintype X] [Fintype Y]
variable {F : Type*} [NormedField F]
  {e : J → ℕ+} {m : J → ℤ} {v : Option Nat.Primes} {σ : K →+* completedAt v}
  {b : ℝ} {h : J → ℝ} {M : Matrix X Y (Puiseux J K)}
  {r : J → ℝ} {z : J → F} {τ : K →+* F}

private theorem Guard.majorant_ext (hb : Guard e m v σ b h M)
    (hp : Pole m M) (hi : Inside e m r z) (compat : ∀ x, ‖τ x‖ = ‖σ x‖)
    (x y) (i) (ht : 0 < ‖term τ z (M x y) i‖) :
    0 ≤ i + m ∧ ‖term τ z (M x y) i‖ ≤
      exp ((b + depth e r m) - depth e (r-h) (i+m)) := by
  have hi' := hp i (by
    intro q
    have : (M x y).coeff i = 0 := Matrix.ext_iff.mpr q x y
    simp [term, this] at ht)
  refine ⟨hi', ?_⟩
  have one := norm_mon_le e (i := i) hi.le_rad (fun j hj =>
    hi.eq_rad j (by have := hi' j; simp at this; omega))
  have two : ‖σ ((M x y).coeff i)‖ ≤ exp (b + depth e h (i+m)) :=
    (entry_le_opNorm v ((coeffM M i).map σ) x y).trans (hb i)
  rw [term, norm_mul, compat]
  refine (mul_le_mul two one (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, depth_sub_left, depth_add_right e r]
  exact exp_le_exp.mpr (by linarith)

theorem Guard.absolute_ext (hb : Guard e m v σ b h M)
    (hp : Pole m M) (hi : Inside e m r z) (hg : ∀ j, h j < r j)
    (compat : ∀ x, ‖τ x‖ = ‖σ x‖) :
    AbsoluteM τ z M := by
  intro x y
  constructor
  · intro i him j hj
    have hm := pole_iff.mp hp x y i him j
    by_contra! hn
    have he := hi.eq_rad j (by simp at hm; omega)
    rw [hj, norm_zero] at he
    exact (rad_pos e r j).ne he
  · refine summable_of_sum_le (fun _ => norm_nonneg _) fun s =>
      sum_le_geo e (fun j => sub_pos.mpr (hg j)) m s
        (hb.majorant_ext hp hi compat x y)

/-- Entrywise hence max-operator norm bound for nonarchimedean
evaluations (no geometric surcharge). -/
theorem Guard.entry_le_ext [IsUltrametricDist F] [CompleteSpace F]
    (hb : Guard e m v σ b h M)
    (hp : Pole m M) (hi : Inside e m r z) (hg : ∀ j, h j < r j)
    (compat : ∀ x, ‖τ x‖ = ‖σ x‖) (x y) :
    ‖evalM τ z M x y‖ ≤ exp (b + depth e r m) := by
  apply le_of_tendsto ((hb.absolute_ext hp hi hg compat x y).hasSum.norm)
  filter_upwards [eventually_ge_atTop ({0} : Finset (J → ℤ))] with s hs'
  have hs : s.Nonempty := (Finset.singleton_nonempty 0).mono hs'
  apply (IsUltrametricDist.isNonarchimedean_norm.apply_sum_le_sup hs).trans
  refine Finset.sup'_le _ _ fun i _ => ?_
  by_cases ht : 0 < ‖term τ z (M x y) i‖
  · obtain ⟨pos, hle⟩ := hb.majorant_ext hp hi compat x y i ht
    exact hle.trans (exp_le_exp.mpr (sub_le_self _
      (depth_nonneg e (fun j => sub_nonneg.mpr (hg j).le) pos)))
  exact (not_lt.mp ht).trans (exp_pos _).le

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
