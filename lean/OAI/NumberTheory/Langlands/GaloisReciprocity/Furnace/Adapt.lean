module

public import OAI.NumberTheory.Langlands.FinLaw.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive objective vs fixed expectation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

variable {ι : Type} [Fintype ι] {Ω : ι → Type}
variable {p : FinLaw (∀ i, Ω i)} {δ : ℝ}

open scoped Classical in
/-- For v,w independent, the pair (vᵢ, v[i←wᵢ]) is independent. -/
def Replaces (p : FinLaw (∀ i, Ω i)) : Prop :=
  ∀ i (f : Ω i → (∀ i, Ω i) → ℝ),
    p.expect (fun w => p.expect (fun v => f (v i) w)) =
    p.expect (fun v => p.expect (fun w => f (v i) (Function.update v i (w i))))

theorem adapt (hp : Replaces p)
    (t : ∀ i, Ω i → (∀ i, Ω i) → ℝ)
    (m : ι → ℝ) (hn : ∀ i, 0 ≤ m i) (hm : ∀ i, m i ≤ δ^4)
    (he : ∑ i, m i = 1)
    (hl : ∀ i a v w, (∀ j, j ≠ i → v j = w j) →
      t i a v - t i a w ≤ 4 * (m i)^2) :
    p.expect (fun w => (∑ i, t i (w i) w) - p.expect (fun v => ∑ i, t i (v i) w)) ≤
      4 * δ^4 := by
  classical
  simp_rw [p.expect_sum, ← Finset.sum_sub_distrib, p.expect_sum]
  have e : 4 * δ^4 = ∑ i, 4 * δ^4 * m i := by rw [← Finset.mul_sum, he, mul_one]
  rw [e]
  apply Finset.sum_le_sum
  intro i _
  rw [p.expect_sub, hp i (t i), ← p.expect_sub]
  apply p.expect_le
  intro v _
  rw [sub_le_comm]
  apply p.le_expect
  intro w _
  rw [sub_le_comm]
  exact (hl i (v i) v _ (fun j h => by simp [h])).trans (by nlinarith [hn i, hm i])

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
