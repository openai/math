module

public import OAI.NumberTheory.Langlands.TimeGroup
public import OAI.MeasureTheory.Langlands.HaarProb
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Haar measure on the time group `ℝ × G`. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.TimeGroup

open MeasureTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure

-- Lebesgue measure on the multiplicative copy of the time line
instance : MeasureSpace (Multiplicative ℝ) := inferInstanceAs (MeasureSpace ℝ)
instance : BorelSpace (Multiplicative ℝ) := inferInstanceAs (BorelSpace ℝ)

instance : IsHaarMeasure (volume : Measure (Multiplicative ℝ)) where
  toIsFiniteMeasureOnCompacts := (inferInstance : IsFiniteMeasureOnCompacts (volume : Measure ℝ))
  toIsOpenPosMeasure := (inferInstance : IsOpenPosMeasure (volume : Measure ℝ))
  map_mul_left_eq_self := map_add_left_eq_self (volume : Measure ℝ)

theorem preserving_toAdd :
    MeasurePreserving (Multiplicative.toAdd : Multiplicative ℝ → ℝ) volume volume :=
  MeasurePreserving.id (volume : Measure ℝ)

theorem preserving_ofAdd :
    MeasurePreserving (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) volume volume :=
  MeasurePreserving.id (volume : Measure ℝ)

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Product of Lebesgue measure and Haar probability. -/
def kappa : Measure (TimeGroup G) := volume.prod (haarProb G)

instance : IsHaarMeasure (kappa G) := by unfold kappa; infer_instance
instance : IsMulRightInvariant (kappa G) := by unfold kappa; infer_instance
instance : IsInvInvariant (kappa G) :=
  ⟨((measurePreserving_inv (volume : Measure (Multiplicative ℝ))).prod
    (measurePreserving_inv (haarProb G))).map_eq⟩

variable {G} {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]

theorem kappa_preserving (f : G →ₜ* H) (hf : Function.Surjective f) :
    MeasurePreserving (map f) (kappa G) (kappa H) :=
  (MeasurePreserving.id _).prod (haarProb_preserving f hf)

end OAI.NumberTheory.Langlands.TimeGroup
