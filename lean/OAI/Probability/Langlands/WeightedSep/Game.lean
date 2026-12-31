module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import OAI.NumberTheory.Langlands.Separation.Minimax
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Mixing outcomes

Finite test minimax for outcomes that can be added: the cost vector on adding
two outcomes is averaged with weights proportional to their masses. There
need not be real or rational rescalings of outcomes.
-/

namespace OAI.Probability.Langlands.WeightedSep

open NumberTheory.Langlands

variable {I : Type*} [Fintype I]

variable {X : Type*}

variable (M : X → ℝ) (C : X → I → ℝ)

/-- If every nonnegative weighted cost can be made to meet target,
one outcome meets all targets with arbitrarily small slack. The outcome space
is arbitrary; we only need positive masses and additive mixing. -/
public theorem mixed_game (hm : ∀ x, 0 < M x)
    (hmix : ∀ x y, ∃ z, M z = M x + M y ∧
      ∀ i, M z * C z i = M x * C x i + M y * C y i)
    {p q : I → ℝ} (hpq : ∀ i, p i < q i)
    (ht : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → ∃ x, ∑ i, w i * (C x i - p i) ≤ 0) :
    ∃ x, ∀ i, C x i < q i := by
  cases isEmpty_or_nonempty I
  · obtain ⟨x,_⟩ := ht 0 (by simp)
    exact ⟨x, isEmptyElim⟩
  let v (x : X) (i : I) := M x * (C x i - q i)
  have ha : ∀ a ∈ Set.range v, ∀ b ∈ Set.range v, a+b ∈ Set.range v := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    obtain ⟨z,h,h'⟩ := hmix x y
    refine ⟨z, funext fun i => ?_⟩
    simp only [Pi.add_apply, v]
    rw [mul_sub, h', h]
    ring
  suffices ∃ y ∈ Set.range v, ∀ i, y i < 0 by
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := this
    exact ⟨x, fun i => sub_neg.mp (neg_of_mul_neg_right (hx i) (hm x).le)⟩
  apply Separation.additive_minimax _ ha
  intro w hw ht'
  obtain ⟨x,hx⟩ := ht w hw
  refine ⟨_,⟨x,rfl⟩,?_⟩
  have e (i) : w i * v x i = M x * (w i * (C x i - q i)) := mul_left_comm ..
  simp_rw [e]
  rw [← Finset.mul_sum]
  refine mul_neg_of_pos_of_neg (hm x) (lt_of_lt_of_le (Finset.sum_lt_sum ?_ ?_) hx)
  · exact fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_left (hpq i).le _) (hw i)
  · have hp : 0 < ∑ i, w i := ht'.symm ▸ one_pos
    obtain ⟨i,hi,hi'⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hw i)).mp hp
    exact ⟨i,hi,mul_lt_mul_of_pos_left (sub_lt_sub_left (hpq i) _) hi'⟩

end OAI.Probability.Langlands.WeightedSep
