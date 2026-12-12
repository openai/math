module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface

/-! # Reference charts in triangle coordinates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology

def Lines (s : Set ℂ) : Prop :=
  ∃ D : Finset (ℂ × ℂ), ∀ z ∈ s, ∃ d ∈ D, ∃ t : ℝ, z = d.1 + t • d.2

variable {ι S : Type} [TopologicalSpace S]

def ReferenceAt (M : Mesh ι) (p : ι → ℂ → S) (K : ℝ) (e : OpenPartialHomeomorph ℂ S)
    (z : ℂ) : Prop :=
  ∃ i, ∃ b ∈ interior patch, ∃ g : ℂ →L[ℝ] ℂ,
    0 < M.sign i * g.det ∧ ‖g‖^2 ≤ K * |g.det| ∧
    ∀ᶠ w in 𝓝 z, e w = p i (b + g (w-z))

structure Reference (M : Mesh ι) (p : ι → ℂ → S) (K : ℝ)
    (e : OpenPartialHomeomorph ℂ S) : Prop where
  bounded : Bornology.IsBounded e.source
  lines : Lines {z ∈ e.source | ¬ ReferenceAt M p K e z}
  upper : ∀ z ∈ e.source, ∀ w ∈ e.source, tread p 1 (e z) (e w) ≤ K * dist z w
  lower : ∀ z ∈ e.source, ∀ w ∈ e.source, dist z w ≤ K * tread p 1 (e z) (e w)

structure Standard (M : Mesh ι) (p : ι → ℂ → S) (K : ℝ)
    (e : OpenPartialHomeomorph ℂ S) : Prop extends Reference M p K e where
  source : e.source = Metric.ball 0 1
  target : {x | tread p 1 x (e 0) < K⁻¹} ⊆ e.target

/-- Uniform reference charts for closed triangle surfaces, §C7. -/
class ReferenceCharts : Prop where
  charts : ∀ n : ℕ, ∃ K > (1:ℝ), ∀ {ι S : Type} [Finite ι] [TopologicalSpace S] [T2Space S]
    {M : Mesh ι} {p : ι → ℂ → S}, M.Presents p → M.Closed → M.Bounded n →
    ∀ x : S, ∃ e, Standard M p K e ∧ e 0 = x

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
