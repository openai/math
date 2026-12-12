module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Weak convergence input
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open MeasureTheory

open Filter
open scoped Topology

/-- Convergence tested on all measurable sets. -/
structure Faint {Ω : Type*} [MeasurableSpace Ω] {I : Type*}
    (μ : Measure Ω) (l : Filter I) (u : I → Ω → ℝ) (f : Ω → ℝ) : Prop where
  approx (i) : Integrable (u i) μ
  integrable : Integrable f μ
  limit {s} (hs : MeasurableSet s) :
    Tendsto (fun i => ∫ x in s, u i x ∂μ) l (𝓝 (∫ x in s, f x ∂μ))

class Peak : Prop where
  weak {Ω : Type} [MeasurableSpace Ω] {I : Type}
    {μ : Measure Ω} [IsFiniteMeasure μ] (l : Ultrafilter I) {u : I → Ω → ℝ}
    (hu : ∀ i, Integrable (u i) μ)
    {C : ℝ} (hC : ∀ i, ∀ᵐ x ∂μ, |u i x| ≤ C) :
    ∃ f, Faint μ l u f

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
