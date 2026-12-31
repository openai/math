module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Domain

/-!
# Tariff format
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clearance

/-- A proposed tariff on a full campaign.

* `g` controls the threshold at a hub, per aperture.
* `C` is the overhead parameter `Layout.C`.
* `bar` gives a width cost clearing a further arithmetic overhead.
-/
structure TariffCard where
  g : ℚ
  C : ℚ

def TariffCard.bar (t : TariffCard) : ℚ := 2 * t.C + 1

variable {Leg : Type} {c : ClockData Leg} {D : Domain c}

def Domain.μ (D : Domain c) : ℝ := D.σ⁻¹ ^ 2

lemma Domain.Good.μ_pos (h : D.Good) : 0 < D.μ := pow_pos (inv_pos.mpr h.pos) _

/-- Lower price limit over an entire domain, independent of donor.
Adequacy (`PriceSheet.Good`) specified separately. -/
structure PriceSheet (_D : Domain c) where
  gmin : ℝ

namespace PriceSheet

structure Offers (p : PriceSheet D) (t : TariffCard) : Prop where
  g_pos : 0 < t.g
  C_pos : 0 < t.C
  le : p.gmin ≤ t.g
  wide : 2 * (t.g : ℝ) < t.C * D.σ

lemma cofinal (p : PriceSheet D) (h : D.Good) (m n : ℝ) :
    ∃ t, p.Offers t ∧ m < (t.g : ℝ) ∧ n < (t.C : ℝ) := by
  obtain ⟨g,hg⟩ := exists_rat_gt (max (max 0 m) p.gmin)
  obtain ⟨C,hC⟩ := exists_rat_gt (max (max 0 n) (2 * (g : ℝ) / D.σ))
  rw [max_lt_iff,max_lt_iff] at hg hC
  exact ⟨⟨g,C⟩,⟨Rat.cast_pos.mp hg.1.1,
    Rat.cast_pos.mp hC.1.1,hg.2.le,(div_lt_iff₀ h.pos).mp hC.2⟩,hg.1.2,hC.1.2⟩

namespace Offers

variable {t : TariffCard} {p : PriceSheet D} (o : p.Offers t)
include o

lemma C_lt_bar : t.C < t.bar := by
  rw [TariffCard.bar,two_mul]
  exact (lt_add_of_pos_right _ o.C_pos).trans (lt_add_of_pos_right _ zero_lt_one)

lemma bar_pos : 0 < t.bar := o.C_pos.trans o.C_lt_bar

lemma wide_at {x : ℝ} (hx : D.σ ≤ x) : 2 * (t.g : ℝ) < t.C * x :=
  o.wide.trans_le (mul_le_mul_of_nonneg_left hx (Rat.cast_nonneg.mpr o.C_pos.le))

lemma covers {a x : ℝ} (ha : 0 < a) (hx : D.σ ≤ x) :
    t.g * a < t.C * a * x := by
  rw [mul_right_comm]
  have hw := o.wide_at hx
  rw [two_mul] at hw
  exact mul_lt_mul_of_pos_right
    ((lt_add_of_pos_right _ (Rat.cast_pos.mpr o.g_pos)).trans hw) ha

end Offers
end PriceSheet

end OAI.NumberTheory.Langlands.LatticeModifications.Clearance
