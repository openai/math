module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.PaletteDefs
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette

/-!
# Contact band budget

In the rank-one panel arrangement of Paper 4 we measure contact at the
native speeds of a common color in both slots. The worker palette
has two scalar-expansion timings within each panel, giving us a
pair of readings to use over a definite band. Its length provides
an explicit *lower-bound* aperture budget: up to this aperture per
unit width of that color, we propose to prove the contact stencil
estimate.

This file just defines the budget and proves its elementary
properties (positivity, continuity and invariance under folding).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData
variable {Leg : Type} (c : ClockData Leg)

/-- Length mass of the contact band between the two extra-expansion times. -/
def linkBand (t : c.Color) (i : c.Panel) : ℝ :=
  Real.exp (c.extraTime t i true) - Real.exp (c.extraTime t i false)

lemma linkBand_pos {t : c.Color} {i : c.Panel} (h : 0 < c.slack t (c.onset i)) :
    0 < c.linkBand t i :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (extraTime_chain h).2.1)

lemma continuous_linkBand (i : c.Panel) : Continuous fun t => c.linkBand t i :=
  (c.continuous_extraTime ..).rexp.sub (c.continuous_extraTime ..).rexp

lemma linkBand_shift (r t i) :
    c.linkBand (c.shift r t) i = c.linkBand t i * Real.exp (c.extend r i) := by
  simp only [linkBand, extraTime_shift, Real.exp_add, sub_mul]


lemma Basic.onset_slack_pos {a : PanelData} {n}
    {t : (a.clock n Leg).Color} (h : (a.clock n Leg).Basic t) (i) :
    0 < (a.clock n Leg).slack t ((a.clock n Leg).onset i) := by
  cases i with
  | inl i => exact h.slack_pos (by exact Nat.zero_lt_succ _) (by change 2 < 5; decide)
  | inr i => exact h.aux_slack_pos ..

variable [Fintype Leg]

open Classical in
/-- Per-width aperture available at the matching color and speeds. -/
def linkBudget (t : c.Color) : ℝ :=
  if h : (Finset.univ (α := c.Panel)).Nonempty then
    Finset.univ.inf' h fun i =>
      c.speed t i * c.linkBand t i / (8 * Fintype.card c.Variant)
  else 1

lemma linkBudget_le (t : c.Color) (i) :
    c.linkBudget t ≤
      c.speed t i * c.linkBand t i / (8 * Fintype.card c.Variant) := by
  rw [linkBudget, dite_eq_left ⟨i, Finset.mem_univ _⟩]
  apply Finset.inf'_le _ (Finset.mem_univ i)

lemma linkBudget_pos {t : c.Color} (h : ∀ i, 0 < c.slack t (c.onset i)) :
    0 < c.linkBudget t := by
  unfold linkBudget
  split
  · rw [Finset.lt_inf'_iff]
    intro i _
    have : 0 < Fintype.card c.Variant := Fintype.card_pos
    exact div_pos (mul_pos (c.speed_pos ..) (c.linkBand_pos (h i))) (by positivity)
  · exact zero_lt_one


lemma Basic.linkBudget_pos {a : PanelData} {n}
    {t : (a.clock n Leg).Color} (h : (a.clock n Leg).Basic t) :
    0 < (a.clock n Leg).linkBudget t :=
  ClockData.linkBudget_pos _ h.onset_slack_pos

lemma linkBudget_shift (r t) : c.linkBudget (c.shift r t) = c.linkBudget t := by
  simp only [linkBudget, speed_shift, linkBand_shift]
  split
  · congr 1
    funext
    field_simp
  · rfl

lemma linkBudget_fold (p f t) : c.linkBudget (c.fold p f t) = c.linkBudget t :=
  c.linkBudget_shift ..

lemma continuous_linkBudget : Continuous c.linkBudget := by
  unfold linkBudget
  split
  · refine Continuous.finset_inf'_apply (f := fun i t =>
      c.speed t i * c.linkBand t i / (8 * Fintype.card c.Variant)) _ ?_
    intro i _
    refine (Continuous.mul ?_ (c.continuous_linkBand i)).div_const _
    exact (continuous_apply _).rexp.inv₀ (fun _ => Real.exp_ne_zero _)
  · exact continuous_const

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
