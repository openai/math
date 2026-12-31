module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
public import OAI.NumberTheory.Langlands.Profile.Interaction

/-!
# Caps and interaction for boxes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections _root_.MeasureTheory Filter TimeGroup

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    {L : ℝ} {x u : Box L}

private theorem mem {a : TimeGroup G} (ha : 0 < u.profile a) :
    a.1.toAdd ∈ u.band.region := by
  rw [Box.profile_apply] at ha
  split at ha
  · assumption
  · exact False.elim (lt_irrefl _ ha)

theorem pressure (a b : TimeGroup G)
    (ha : 0 < u.profile a) (hb : 0 < x.profile b) :
    scale a * (u.profile a + x.profile b) ≤ (x.age + u.age) * u.band.upper := by
  rw [Box.profile_apply,Box.profile_apply, ite_eq_left (mem ha), ite_eq_left (mem hb),
    add_comm,mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mem ha).2)
    (add_nonneg x.pos.le u.pos.le)

theorem short_pressure (h : x.band = u.band) {s : ℝ} (hs : 0 < s)
    (hs' : s ≤ (u.age - x.age) * u.band.lower)
    (a : TimeGroup G) (ha : 0 < x.profile a) :
    s ≤ scale a * (u.profile a - x.profile a) := by
  have he := mem ha
  rw [h] at he
  rw [Box.profile_apply, Box.profile_apply, ite_eq_left (mem ha),ite_eq_left he,mul_comm]
  exact hs'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he.1.le)
    (pos_of_mul_pos_left (hs.trans_le hs') u.band.lower_pos.le).le)

theorem band_interaction [Group G] [BorelSpace G] [IsTopologicalGroup G]
    (h : x.band = u.band) :
    u.profile.interaction x.profile (1 : TimeGroup G) = x.age * u.moment := by
  rw [Profile.interaction, ← u.moment_profile (G := G), Profile.moment,
    ← integral_const_mul]
  congr 1
  funext a
  rw [mul_one,Box.profile_apply,Box.profile_apply,h]
  unfold scale
  split <;> ring
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
