module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DirichletDensity

/-!
# Reflection on closed triangle surfaces

*Arithmetic estimates*, §C.8.

Suppose we have a fixed finite collection of Lipschitz maps from
triangles. Pair the edges, matching the maps; choose consistently
signed orientations; give each triangle a smooth metric (possible
jumps at edges). Compare *any two* such. Both closed costs are
finite; with the same orientations the defect (cost minus energy)
is unchanged; with reversed orientations the defects cancel.
The constructions of the conformal surfaces and compatibility of
closed costs with sampling are discussed on other fronts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

/-- Energy in a presentation (face metric given by coframes `g`). -/
def charge {ι : Type} {X : Type*} [PseudoMetricSpace X]
    (g : Cloth ι) (f : ι → ℂ → X) : ℝ :=
  ∑' i, energy (g i) (f i) patch

/-- The conclusions of reflection. `A, B` are costs, `a, b` are energies. -/
structure Mirror (A B : ℝ≥0∞) (a b : ℝ) (rev same : Prop) : Prop where
  finite : A ≠ ⊤
  finite' : B ≠ ⊤
  reflection : rev → A.toReal + B.toReal = a + b
  odd : rev → A.toReal - a = -(B.toReal - b)
  invariant : same → A.toReal - a = B.toReal - b
  repair : same → a = b → A = B

/-- Reflection, including re-pairing invariance. In `repair`, if keeping
the same coframes, the energy identity just reads `charge g f = charge g f`. -/
class Principle.{u} : Prop where
  law {ι : Type} [Finite ι]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [DiskSpace X] [CompleteSpace X] [Nonempty X] [PureSpace X]
      {S T : Type}
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {M N : Mesh ι} {g h : Cloth ι} {p : ι → ℂ → S} {q : ι → ℂ → T}
      {f : ι → ℂ → X} {L : ℝ≥0} {F : S → X} {G : T → X}
      (hp : M.Realizes g p) (hq : N.Realizes h q)
      (hf : FaceLip L f)
      (hF : ∀ i, EqOn (F ∘ p i) (f i) patch)
      (hG : ∀ i, EqOn (G ∘ q i) (f i) patch) :
    Mirror (cost F) (cost G) (charge g f) (charge h f)
      (N.neg = M.rev.neg) (N.neg = M.neg)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
