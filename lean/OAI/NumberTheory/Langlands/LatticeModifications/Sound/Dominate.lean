module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sound
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Dominate countably many raw representatives
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sound

open Filter
open scoped Ac

universe u v

variable {I : Type u} {U : UFrame I} [U.CI] (S : Sound U)
variable {C : I → Ac.{v}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [Serre.Available.{max u v}]
variable {X : ∀ i, C i}

/-- Lift a subobject at the limit which dominates countably many
families of representatives, to simultaneously dominate each
family on a large set. -/
lemma dominate {x : Sb (S.base X)} {K : Type*} [Countable K]
    (y : K → ∀ i, Sb (X i)) (hy : ∀ k, S.sub (y k) ≤ x) :
    ∃ z, S.sub z = x ∧ ∀ k, ∀ᶠ i in U.f, y k i ≤ z i := by
  classical
  obtain ⟨x,rfl⟩ := S.sub_surjective x
  let P (i : I) (k : K ⊕ ℕ) (a : Sb (X i)) : Prop :=
    match k with
    | .inl j => y j i ≤ a
    | .inr n => x i ≤ a ∧ gap a (x i) ≤ 1 / (n + 1 : ℝ) * S.scale i
  obtain ⟨z,hz⟩ := U.saturation (P := P) (by
    intro s
    have : ∃ z, x ≤ z ∧ S.sub z ≤ S.sub x ∧ ∀ j, .inl j ∈ s → y j ≤ z := by
      induction s using Finset.induction_on with
      | empty => exact ⟨x, le_rfl, le_rfl, by simp⟩
      | insert k s _ ih =>
        obtain ⟨z,hz,le,dom⟩ := ih
        cases k with
        | inr => exact ⟨z,hz,le, by simpa using dom⟩
        | inl k =>
          refine ⟨z ⊔ y k, hz.trans le_sup_left, ?_, ?_⟩
          · rw [S.sub_sup]
            exact sup_le le (hy k)
          · intro j h
            rcases Finset.mem_insert.mp h with eq | mem
            · cases eq; exact le_sup_right
            · exact (dom j mem).trans le_sup_left
    obtain ⟨z,hz,le,dom⟩ := this
    have : ∀ᶠ i in U.f, ∀ k ∈ s, P i k (z i) := by
      rw [eventually_all_finset]
      rintro (j | n) mem
      · exact Eventually.of_forall (dom _ mem)
      · have h : 0 < 1 / (n + 1 : ℝ) := one_div_pos.mpr (add_pos_of_nonneg_of_pos
          (Nat.cast_nonneg n) zero_lt_one)
        filter_upwards [(S.sub_le_iff ..).mp le _ h] with i hi using ⟨hz i, hi⟩
    filter_upwards [this] with i hi using ⟨_,hi⟩)
  refine ⟨z, le_antisymm ((S.sub_le_iff ..).mpr ?_) (S.sub_mono ?_), fun k => hz (.inl k)⟩
  · intro ε he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
    filter_upwards [hz (.inr n)] with i hi
    exact hi.2.trans (mul_le_mul_of_nonneg_right hn.le (S.scale_pos i).le)
  · filter_upwards [hz (.inr 0)] with i hi using hi.1
