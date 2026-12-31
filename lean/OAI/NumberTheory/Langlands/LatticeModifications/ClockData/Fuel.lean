module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Budget

/-!
# Stocks that can service a velocity

`fuel` is `linkBudget` with explicit (not necessarily onset)
velocity. The condition `Spans` leaves room for a fixed-width
temperature probe throughout each striker band, higher than
the tested velocity there, lower than the already anchored
predecessor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData
variable {Leg : Type} (c : ClockData Leg)

def reach (t : c.Color) (w : c.Panel → ℝ) (i : c.Panel) :=
  w i * Real.exp (c.extraTime t i true - c.extraTime t i false)

structure Spans (p : ℕ) (l : List Leg) (t : c.Color) (w : c.Panel → ℝ) : Prop where
  native : c.Native p l w
  pairwise : l.Pairwise fun i i' ↦ c.reach t w (.inl i') < w (.inl i)
  ratio : ∀ i i', c.reach t w (.inl i') < p * w (.inl i)

variable [Fintype Leg]

open Classical in
def fuel (t : c.Color) (w : c.Panel → ℝ) : ℝ :=
  if h : (Finset.univ (α := c.Panel)).Nonempty then
    Finset.univ.inf' h fun i =>
      w i * c.linkBand t i / (8 * Fintype.card c.Variant)
  else 1

@[simp] lemma fuel_speed (t : c.Color) :
    c.fuel t (c.speed t) = c.linkBudget t :=
  rfl

lemma fuel_le (t : c.Color) (w) (i) :
    c.fuel t w ≤ w i * c.linkBand t i / (8 * Fintype.card c.Variant) := by
  rw [fuel, dite_eq_left ⟨i, Finset.mem_univ _⟩]
  apply Finset.inf'_le _ (Finset.mem_univ i)

lemma fuel_pos {t : c.Color} {w : c.Panel → ℝ} (hw : ∀ i, 0 < w i)
    (h : ∀ i, 0 < c.slack t (c.onset i)) : 0 < c.fuel t w := by
  unfold fuel
  split
  · rw [Finset.lt_inf'_iff]
    intro i _
    have : 0 < Fintype.card c.Variant := Fintype.card_pos
    exact div_pos (mul_pos (hw i) (c.linkBand_pos (h i))) (by positivity)
  · exact zero_lt_one

lemma continuous_fuel : Continuous fun x : c.Color × (c.Panel → ℝ) => c.fuel x.1 x.2 := by
  unfold fuel
  split
  · refine Continuous.finset_inf'_apply (f := fun i (x : c.Color × (c.Panel → ℝ)) =>
      x.2 i * c.linkBand x.1 i / (8 * Fintype.card c.Variant)) _ ?_
    intro i _
    exact (((continuous_apply i).comp continuous_snd).mul
      ((c.continuous_linkBand i).comp continuous_fst)).div_const _
  · exact continuous_const

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
