module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Console
import OAI.NumberTheory.Langlands.Length.LengthBipro
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-! # Console sizes -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
variable {X B : D} {K J : Type}

namespace Console
variable [Fintype J] {M : J → Layout B} (c : Console X M)


omit [Tensor D] in
lemma eave_le {p : ℝ} (bd : ∀ j, len D (M j).D ≤ p) :
    len D (eave M) ≤ Fintype.card J * p := by
  rw [eave,(len D).apply_bipro,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ => bd j

lemma size {p ε : ℝ} {f : J → Quiz (X ⊗ₒ B)}
    (fit : ∀ j, (c.item j).Fits (f j) p ε) :
    len D c.trunk ≤ Fintype.card J * p ∧
    len D c.host ≤ len D X + len D X + Fintype.card J * p := by
  rw [← nsmul_eq_mul,← Finset.card_univ,←Finset.sum_const]
  constructor
  · rw [trunk,(len D).apply_bipro]
    exact Finset.sum_le_sum fun j _ => (fit j).tgt
  · rw [host,(len D).apply_bipro]
    unfold ports wire
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    exact add_le_add (by simp [two_mul]) (Finset.sum_le_sum fun j _ => (fit j).size)

end Console
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
