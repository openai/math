module

public import OAI.NumberTheory.ShaFiniteness.Green.Asum
import OAI.NumberTheory.RankCircuits.EC.World

/-!
# Determinant estimate varying over absolute places

We recall that a `World` gives an absolute value on `ℂ` by means of an isomorphism
to the complex field or a `Cp`. The factor from applying the triangle inequality
to a determinant expansion is paid only at the complex places.
-/

public section

namespace SAV.Volume

open Finset Real OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

private lemma loss_eq (w : World) {x : ℝ} (hx : 0 < x) :
    w.loss x = exp (winf (log x) w) := by
  cases w
  · exact (exp_log hx).symm
  · exact exp_zero.symm

/-- Bound a sum by a common bound on the terms, allowing a cardinal factor
at the archimedean places. -/
lemma sum_estimate {ι : Type*} [Fintype ι] [Nonempty ι] (w : World) {t : ℝ}
    {f : ι → ℂ} (h : ∀ i, w.v (f i) ≤ exp t) :
    w.v (∑ i, f i) ≤ exp (winf (log (Fintype.card ι)) w + t) := by
  have := w.v_sum univ _ (exp_pos _).le fun i _ => h i
  rwa [card_univ, loss_eq _ (by positivity), ← exp_add] at this

/-- Archimedean indicator preserves inequalities. -/
lemma winf_mono {x y : ℝ} (h : x ≤ y) (w : World) : winf x w ≤ winf y w := by
  cases w
  · exact h
  · exact le_rfl

/-- Estimate a determinant with separate bounds for the rows. -/
lemma det_estimate {ι : Type*} [Fintype ι] [DecidableEq ι] (w : World) {t : ι → ℝ}
    {A : Matrix ι ι ℂ} (h : ∀ i j, w.v (A i j) ≤ exp (t i)) :
    w.v A.det ≤ exp (winf (Fintype.card ι * log (Fintype.card ι)) w + ∑ i, t i) := by
  have hl : log (Fintype.card (Equiv.Perm ι)) ≤ Fintype.card ι * log (Fintype.card ι) := by
    rw [Fintype.card_perm, ← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow _)
  apply le_trans _ (exp_le_exp.mpr (add_le_add_left (winf_mono hl w) _))
  rw [Matrix.det_apply]
  apply sum_estimate
  intro σ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
    simp only [hσ, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul,
      map_neg_eq_map, map_prod] <;>
    rw [← Equiv.sum_comp σ t, exp_sum] <;>
    exact prod_le_prod₀ (fun _ _ => w.v.nonneg _) (fun _ _ => h _ _)

end SAV.Volume
