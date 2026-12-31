module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.White
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Horizontal fee labels

Bare widths and fee, allowed when the bare width is white and
fee is nonnegative ≤ aperture × total width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply

/-- The bill for width `x` at aperture `a`. -/
def cap (F : Face) (a : ℚ) (x : Col → ℚ) := a * ∑ c ∈ F, x c

/-- Live label. -/
structure Live (F : Face) (a : ℚ) (x : Col → ℚ) (b : ℚ) : Prop where
  white : F.White x
  nonneg : 0 ≤ b
  le : b ≤ cap F a x

variable {F : Face} {a : ℚ} {x y : Col → ℚ} {b c : ℚ}

lemma Live.add (h : Live F a x b) (k : Live F a y c) :
    Live F a (x + y) (b + c) where
  white := {
    supports := fun i hi => by simp [h.white.supports i hi, k.white.supports i hi]
    nonneg := fun i => add_nonneg (h.white.nonneg i) (k.white.nonneg i)
    positive := fun r hr => by
      obtain ⟨i, hi⟩ := h.white.positive r hr
      exact ⟨i, add_pos_of_pos_of_nonneg hi (k.white.nonneg _)⟩
  }
  nonneg := add_nonneg h.nonneg k.nonneg
  le := by
    simpa [cap, Finset.sum_add_distrib, mul_add] using add_le_add h.le k.le

lemma live_zero (ha : 0 < a) (h : F.White x) : Live F a x 0 :=
  ⟨h, le_rfl, mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => h.nonneg _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.XP
