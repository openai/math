module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Defs

/-!
# Bounds through evaluation

Moved from FullBand.Shear; credits as there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates Matrix
open scoped Alphabet

namespace LimitStates.Batch
variable [Digit] {α : Type*} (B : Batch α) [B.VanishingBatch]

lemma eval_const (c : ℝ) : B.eval (fun _ => c) = 0 := by
  rw [Scale.eval_eq_zero_iff]
  simpa using (VanishingBatch.weight (B := B)).mul_const c

lemma eval_nonpos_of_bound {f : α → ℝ} (c : ℝ) (h : ∀ᶠ i in B.U, f i ≤ c) :
    B.eval f ≤ 0 :=
  le_trans (B.eval_mono h) (B.eval_const c).le

lemma eval_zero_of_bound {f : α → ℝ} (c : ℝ) (h : ∀ᶠ i in B.U, |f i| ≤ c) :
    B.eval f = 0 := by
  have := B.eval_nonpos_of_bound c h
  rwa [Scale.eval_abs, abs_nonpos_iff] at this

lemma eval_le_of_add_bound {f g : α → ℝ} (c : ℝ)
    (h : ∀ᶠ i in B.U, f i ≤ g i + c) : B.eval f ≤ B.eval g :=
  le_trans (B.eval_mono h) (by rw [Scale.eval_add, B.eval_const, add_zero])

lemma eval_eq_of_bound {f g : α → ℝ} (c : ℝ)
    (h : ∀ᶠ i in B.U, |f i - g i| ≤ c) : B.eval f = B.eval g := by
  have := B.eval_zero_of_bound c h
  rwa [Scale.eval_sub, sub_eq_zero] at this

lemma eval_log_nonpos {F : Type*} [SeminormedAddCommGroup F] {z : α → F}
    (c : ℝ) (h : ∀ᶠ i in B.U, ‖z i‖ ≤ c) :
    B.eval (fun i => Real.log ‖z i‖) ≤ 0 :=
  B.eval_nonpos_of_bound c (h.mono fun _ hi => (Real.log_le_self (norm_nonneg _)).trans hi)

end LimitStates.Batch

end OAI.NumberTheory.Transcendence.PeriodBounds
