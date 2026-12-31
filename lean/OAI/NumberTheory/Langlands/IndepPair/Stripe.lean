module

public import OAI.NumberTheory.Langlands.IndepPair
import Mathlib.Tactic.Ring

/-!
# Intersecting rectangles with stripes

For an independent pair of ranked lattices, a rectangle `x × y` intersected with
a union of coordinate stripes `a × _ ∪ _ × b` behaves as for sets; also the gap
factors. This is elementary from modularity/valuation.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.IndepPair

variable {L M N : Type*}
  [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M]
  [Lattice N] [BoundedOrder N] [Ranked N]
  (P : IndepPair L M N)

private theorem rk_stripe_inside (x a : L) (y b : M) :
    rk (P.rect (x ⊓ a) y ⊔ P.rect x (y ⊓ b)) =
      rk x * rk y - gap x a * gap y b := by
  rw [eq_sub_iff_add_eq.mpr (rk_sup_add_rk_inf (P.rect (x ⊓ a) y) (P.rect x (y ⊓ b))),
    rect_inf_rect, inf_eq_left.mpr (inf_le_left : x ⊓ a ≤ x),
    inf_eq_right.mpr (inf_le_left : y ⊓ b ≤ y), rk_rect, rk_rect, rk_rect]
  unfold gap
  ring

private theorem gap_rect_stripe_of_le {x a : L} {y b : M} (ha : a ≤ x) (hb : b ≤ y) :
    gap (P.rect x y) (P.left a ⊔ P.right b) = gap x a * gap y b := by
  have hi : P.rect x y ⊓ (P.left a ⊔ P.right b) = P.rect (x ⊓ a) y ⊔ P.rect x (y ⊓ b) := by
    rw [inf_eq_right.mpr ha, inf_eq_right.mpr hb, rect, rect, rect]
    rw [inf_comm, ← inf_assoc,
      sup_inf_assoc_of_le _ (OrderHomClass.monotone P.left ha),
      inf_comm (P.right b), sup_comm,
      sup_inf_assoc_of_le _ (inf_le_right.trans (OrderHomClass.monotone P.right hb)), sup_comm]
  rw [gap, rk_rect, hi, rk_stripe_inside, sub_sub_cancel]

theorem gap_rect_stripe (x : L) (y : M) (a : L) (b : M) :
    gap (P.rect x y) (P.left a ⊔ P.right b) = gap x a * gap y b := by
  have he : P.rect (x ⊔ a) (y ⊔ b) ⊔ (P.left a ⊔ P.right b) =
      P.rect x y ⊔ (P.left a ⊔ P.right b) := by
    refine le_antisymm (sup_le ?_ le_sup_right)
      (sup_le_sup (P.rect_mono le_sup_left le_sup_left) le_rfl)
    rw [sup_rect, rect_sup]
    exact sup_le (sup_le le_sup_left
      (inf_le_right.trans (le_sup_right.trans le_sup_right)))
      (inf_le_left.trans (le_sup_left.trans le_sup_right))
  rw [gap_eq, ← he, ← gap_eq, P.gap_rect_stripe_of_le le_sup_right le_sup_right]
  simp only [gap_eq, sup_assoc, sup_idem]

theorem rect_inf_stripe (x : L) (y : M) (a : L) (b : M) :
    P.rect x y ⊓ (P.left a ⊔ P.right b) =
      P.rect (x ⊓ a) y ⊔ P.rect x (y ⊓ b) := by
  refine (eq_of_le_of_rk_ge ?_ ?_).symm
  · exact sup_le
      (le_inf (P.rect_mono inf_le_left le_rfl) ((P.rect_mono inf_le_right le_rfl).trans
        (inf_le_left.trans le_sup_left)))
      (le_inf (P.rect_mono le_rfl inf_le_left) ((P.rect_mono le_rfl inf_le_right).trans
        (inf_le_right.trans le_sup_right)))
  · rw [rk_stripe_inside, ← P.gap_rect_stripe, gap, rk_rect, sub_sub_cancel]

end OAI.NumberTheory.Langlands.IndepPair
