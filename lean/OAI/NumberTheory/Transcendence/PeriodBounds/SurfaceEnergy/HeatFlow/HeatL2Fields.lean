module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PolynomialGrowth

/-!
# L² field vocabulary

*Arithmetic estimates* §C.10. We use representatives (pseudometric space);
sections are genuine sections even on null sets, with measurability
required only for the completed measure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric Set MeasureTheory

variable {S T : Type} {X : Type*} [PseudoMetricSpace X]

open scoped Classical in
/-- Pointwise distance downstairs. Use with equivariant fields. -/
def gap (p : T → S) (f h : T → X) (x : S) : ℝ :=
  if hx : ∃ y, p y = x then dist (f hx.choose) (h hx.choose) else 0

variable [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S] (g : ConformalMetric S)

/-- L² distance on fields `Square g ρ`. -/
def d₂ (p : T → S) (f h : T → X) : ℝ :=
  √(∫ x, gap p f h x ^ 2 ∂g.area)

variable [TopologicalSpace T]

/-- Sections representing points in L² (based at an admissible field). -/
structure Square {p : T → S} (ρ : deck p →* (X ≃ᵢ X)) (f : T → X) : Prop where
  eqv : Equivariant ρ f
  patch (s : Set S) (hs : IsOpen s) (c : S → T) (hc : ContinuousOn c s)
    (hl : ∀ x ∈ s, p (c x) = x) :
    AEStronglyMeasurable (f ∘ c) (g.area.restrict s)
  reference : ∃ h : T → X, Admissible g ρ h ∧ Integrable (fun x => gap p f h x ^ 2) g.area

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
