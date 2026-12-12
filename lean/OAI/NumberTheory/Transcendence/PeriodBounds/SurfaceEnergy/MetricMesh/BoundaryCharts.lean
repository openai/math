module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceCharts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Double

/-!
# Reference charts at a boundary
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set

/-- Region of a surface swept out by faces of the given color. -/
def bank {ι S : Type} (p : ι → ℂ → S) (shade : ι → Bool) (b : Bool) : Set S :=
  {x | ∃ i, shade i = b ∧ ∃ z ∈ patch, p i z = x}

/-- Boundary version using the double. In particular, the
reference charts (on full open disks) present each side
as cut out by a closed half-plane. -/
def Border : Prop :=
  ∀ n : ℕ, ∃ K > (1:ℝ), ∀ {ι S : Type} [Finite ι] [TopologicalSpace S] [T2Space S]
    {M : Mesh ι} {p : ι × Bool → ℂ → S}, M.double.Presents p → M.Bounded n →
    ∀ x : S, ∃ e, Standard M.double p K e ∧ e 0 = x ∧
      ∃ t : ℝ, ∀ z ∈ e.source,
        (e z ∈ bank p Prod.snd false ↔ t ≤ z.im) ∧
        (e z ∈ bank p Prod.snd true ↔ z.im ≤ t)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
