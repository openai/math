module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Prices

/-!
# Height budget for a home tube

The height is a function of the box radius and the original card, not
the donor grade. This uniformity is useful for additional sponsors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clearance.TariffCard

variable (t : Clearance.TariffCard)

def height (s : ℚ) : ℚ := 4*|s| + t.bar

lemma bar_le_height (s : ℚ) : t.bar ≤ t.height s :=
  le_add_of_nonneg_left (by positivity)

lemma room_height {s x z : ℚ}
    (hx : -|s| ≤ x) (hz : t.height s ≤ z) :
    t.bar + 3*|s| ≤ x + z := by
  unfold height at hz
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Clearance.TariffCard
