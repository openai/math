module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Order

/-!
# Macroscopic bounds for a boiler

A manometer gives radius-dependent bounds for the geometry in
the multipliers argument. Common bounds work under finite changes
of the data. Here `R, δ, η` will always be strictly positive;
for convenience we extend the bounds arbitrarily positively.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

/-- Uniform geometry bounds. -/
structure Manometer where
  /-- Maximum number of active slots. -/
  slots : ℕ
  /-- Upper bound for the normalized mass (rank) at width bounded by R.
  At 1 also bounds unit-width ray volume. -/
  ceiling : ℝ → ℝ
  /-- Lower bound for unit-width ray volume (coefficient of the ray volume function). -/
  gem : ℝ
  /-- In a bank or general insertion of total width ≤ R and probe
  width δ-fat (or just balanced in the zero-tolerance case),
  prepared via prices shifted by at most η:
  upper bound for mass of the whole sampler over the input aperture. -/
  upper : ℝ → ℝ → ℝ → ℝ
  /-- ... and lower bound for mass over the probe aperture; only needed if the
  probe is δ-fat. -/
  lower : ℝ → ℝ → ℝ → ℝ
  ceiling_pos R : 0 < ceiling R
  gem_pos : 0 < gem
  upper_pos R δ η : 0 < upper R δ η
  lower_pos R δ η : 0 < lower R δ η

namespace Manometer

structure To (a b : Manometer) : Prop where
  slots : a.slots ≤ b.slots
  ceiling : a.ceiling ≤ b.ceiling
  gem : b.gem ≤ a.gem
  upper : a.upper ≤ b.upper
  lower : b.lower ≤ a.lower

instance : Preorder Manometer where
  le := To
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h k :=
    ⟨h.slots.trans k.slots, h.ceiling.trans k.ceiling, k.gem.trans h.gem,
     h.upper.trans k.upper, k.lower.trans h.lower⟩

theorem to_of_le {a b : Manometer} (h : a ≤ b) : a.To b := h

instance : Inhabited Manometer := ⟨{
  slots := 1
  ceiling _ := 1
  gem := 1
  upper _ _ _ := 1
  lower _ _ _ := 1
  ceiling_pos _ := one_pos
  gem_pos := one_pos
  upper_pos _ _ _ := one_pos
  lower_pos _ _ _ := one_pos }⟩

instance : IsDirectedOrder Manometer where
  directed a b := by
    refine ⟨{
      slots := max a.slots b.slots
      ceiling := a.ceiling ⊔ b.ceiling
      gem := a.gem ⊓ b.gem
      upper := a.upper ⊔ b.upper
      lower := a.lower ⊓ b.lower
      ceiling_pos _ := lt_of_lt_of_le (a.ceiling_pos _) le_sup_left
      gem_pos := lt_min a.gem_pos b.gem_pos
      upper_pos _ _ _ := lt_of_lt_of_le (a.upper_pos ..) le_sup_left
      lower_pos _ _ _ := lt_min (a.lower_pos ..) (b.lower_pos ..)
    }, ⟨le_max_left .., le_sup_left, inf_le_left, le_sup_left, inf_le_left⟩,
       ⟨le_max_right .., le_sup_right, inf_le_right, le_sup_right, inf_le_right⟩⟩


theorem common {ι : Type*} [Finite ι] (m : ι → Manometer) :
    ∃ M, ∀ i, (m i).To M := by
  obtain ⟨M,h⟩ := Finite.bddAbove_range m
  exact ⟨M,fun i => h ⟨i, rfl⟩⟩

end Manometer

end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
