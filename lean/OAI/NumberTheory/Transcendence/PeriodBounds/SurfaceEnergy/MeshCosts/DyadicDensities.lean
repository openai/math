module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PlanarExtension
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.TriangleAssignments
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.DyadicRefinement

/-!
# Dyadic scattering

Seeking local densities reproducing a weak limit of triangle assignments.
At each resolution, write the assigned value as total of a signed density on
that panel, bounded in modulus by the area density.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

variable {X : Type u}

/-- Refined value. -/
def shower (b : (ℂ → X) → ℝ) (n : ℕ) (f : ℂ → X) : ℝ :=
  ∑ p : Panel n, b (f ∘ p.map)

def old (B : Form X) (f : ℂ → X) : ℝ :=
  B.total f patch

variable [MetricSpace X] [WSpace X] [Space X]

/-- Letter with densities attached. -/
structure Ink (B : Form X) : Prop extends Drop B, Letter (old B)

/-- Refinement compatibility for this special way of cutting up a triangle. -/
def Stays (b : (ℂ → X) → ℝ) : Prop :=
  ∀ n f, Thick f → shower b n f = b f

class DyadicDensities : Prop where
  extract
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {b : (ℂ → X) → ℝ} (h : Letter b) :
    ∃ B : Form X, Ink B ∧
      (Stays b → ∀ f, Thick f → old B f = b f)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
