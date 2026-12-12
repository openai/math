module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Shannon

/-!
# From distances for refinements to both comparisons

Similar triangle step in OAI.NumberTheory.Transcendence.Schanuel.GridAction.Glow; credits as there
and in D.Readout.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureCalibration

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation Filter Topology
open scoped Alphabet

variable [Digit]

variable {X : Type} [Alphabet X] {P : Type*} [PseudoMetricSpace P]

/-- Comparisons. `v` = normalization (e.g. inverse birth level). -/
structure Reaches (t v : ℝ) (r : ∀ {Y : Type}, (X → Y) → P) : Prop where
  across {Y Z : Type} (f : X → Y) (g : X → Z) (h : Refines f g) :
    dist (r f) (r g) = t * √(v * (unif X).CE f g)
  cmp {Y Z : Type} (f : X → Y) (g : X → Z) :
    dist (r f) (r g) ≤ t * (√(v * (unif X).CE f g) + √(v * (unif X).CE g f))

lemma Reaches.route {t v : ℝ} (ht : 0 ≤ t)
    (r : ∀ {Y : Type}, (X → Y) → P)
    (step : ∀ {Y Z : Type} (f : X → Y) (g : X → Z), Refines f g →
      dist (r f) (r g) ^ 2 = t ^ 2 * (v * (shannon f - shannon g))) : Reaches t v (@r) := by
  have calcD {Y Z : Type} (f : X → Y) (g : X → Z) (h : Refines f g) :
      dist (r f) (r g) = t * √(v * (shannon f - shannon g)) := by
    rw [← Real.sqrt_sq dist_nonneg, step f g h, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  constructor
  · intro Y Z f g h
    rw [calcD f g h, ← shannon_eq (f := f ⊔ᵣ g) .fst ((Refines.refl f).pair h)]
    unfold shannon
    rw [Law.H_pair, add_sub_cancel_right]
  · intro Y Z f g
    refine (dist_triangle _ (r (f ⊔ᵣ g)) _).trans ?_
    rw [dist_comm, calcD (f ⊔ᵣ g) f .fst, calcD (f ⊔ᵣ g) g .snd, add_comm, mul_add]
    apply add_le_add
    · unfold shannon
      rw [Law.H_pair, add_sub_cancel_right]
    · unfold shannon
      rw [Law.H_pair_comm, Law.H_pair, add_sub_cancel_right]

end OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureCalibration
