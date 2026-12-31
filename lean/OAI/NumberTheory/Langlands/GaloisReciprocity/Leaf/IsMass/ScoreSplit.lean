module

public import OAI.NumberTheory.Langlands.RankedBasic

/-! Algebra of splitting nonfaithful overlaps. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

variable {L : Type*} [Lattice L]

/-- Lattice length, not required to detect zero. -/
structure IsMass (m : L → ℝ) : Prop where
  nn (x) : 0 ≤ m x
  mono : Monotone m
  add (x y) : m (x ⊔ y) + m (x ⊓ y) = m x + m y

namespace IsMass

variable {m : L → ℝ} (h : IsMass m)

include h

theorem step {a b x y : L} (ha : a ≤ x) (hb : b ≤ y) :
    m (x ⊓ y) - m (a ⊓ b) ≤ m x - m a + (m y - m b) := by
  linarith [h.add x y, h.add a b, h.mono (sup_le_sup ha hb)]

theorem untouched {a b p q : L} (ha : a ≤ p) (hb : b ≤ q) (hz : m (p ⊓ q) = 0) :
    m (a ⊔ b) = m a + m b := by
  simpa only [le_antisymm ((h.mono (inf_le_inf ha hb)).trans_eq hz) (h.nn _), add_zero]
    using h.add a b

theorem split {p q x y x₁ x₂ y₁ y₂ : L}
    (hz : m (p ⊓ q) = 0)
    (hx₁ : x₁ ≤ p) (hx₂ : x₂ ≤ q) (hy₁ : y₁ ≤ p) (hy₂ : y₂ ≤ q)
    (hx : x₁ ⊔ x₂ ≤ x) (hy : y₁ ⊔ y₂ ≤ y)
    (mx : m x = m x₁ + m x₂)
    (my : m y = m y₁ + m y₂) :
    m (x ⊓ y) = m (x₁ ⊓ y₁) + m (x₂ ⊓ y₂) := by
  rw [← h.untouched hx₁ hx₂ hz] at mx
  rw [← h.untouched hy₁ hy₂ hz] at my
  have eq : m ((x₁ ⊔ x₂) ⊓ (y₁ ⊔ y₂)) = m (x ⊓ y) := by
    apply le_antisymm (h.mono (inf_le_inf hx hy))
    linarith [h.step hx hy]
  have E := h.add (x₁ ⊔ x₂) (y₁ ⊔ y₂)
  rw [eq, sup_sup_sup_comm,
      h.untouched (sup_le hx₁ hy₁) (sup_le hx₂ hy₂) hz,
      h.untouched hx₁ hx₂ hz, h.untouched hy₁ hy₂ hz] at E
  linarith [h.add x₁ y₁, h.add x₂ y₂]

end IsMass
end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
