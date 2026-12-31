module

public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Crude scale separations for pricing estimates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Micro

open Analysis.Langlands

open Real Filter

/-- Crude separation bounds. -/
abbrev Giant (m : Micro) :=
  (2 : ℝ) ^ (1000000 : ℝ) ≤ m.lg ∧ m.lg ^ (10000000 : ℝ) ≤ m.M

/-- Scale for constants. -/
abbrev shoe (m : Micro) : ℝ := m.lg ^ (0.001 : ℝ)

/-- Positive, fits in the constants range. -/
abbrev Wrap (m : Micro) (x : ℝ) := m.shoe⁻¹ ≤ x ∧ x ≤ m.shoe

lemma shoe_pos (m : Micro) : 0 < m.shoe := by unfold shoe; positivity

lemma Wrap.pos {m : Micro} {x} (h : m.Wrap x) : 0 < x :=
  lt_of_lt_of_le (inv_pos.mpr m.shoe_pos) h.1

abbrev growing : Filter Micro := comap M atTop

lemma via_big {P : Micro → Prop}
    (h : ∀ U : UFrame Micro, BigMicro U (fun i => i) → ∀ᶠ m in U.f, P m) :
    ∀ᶠ m in growing, P m := by
  apply Growth.eventually
  intro U hu
  exact h U (tendsto_iff_comap.mpr hu)

lemma giant : ∀ᶠ m in growing, Giant m := by
  refine via_big fun U h => Eventually.and ?_ ?_ <;> growth [h.scale]

lemma le_shoe (x : ℝ) : ∀ᶠ m in growing, x ≤ m.shoe := by
  refine via_big fun U h => ?_
  growth [h.scale]

lemma wrap {x : ℝ} (hx : 0 < x) : ∀ᶠ m in growing, m.Wrap x := by
  refine via_big fun U h => Eventually.and ?_ ?_ <;> growth [h.scale,hx]

end OAI.NumberTheory.Langlands.LatticeModifications.Micro
