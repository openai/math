module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ClosedReflection

/-!
# Triangle assignments for closed-surface signed contribution

*Arithmetic estimates* C.16. First step to existence of a primitive.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

variable {X : Type*} [MetricSpace X] [WSpace X] [Space X]

/-- A preliminary triangle assignment. No additivity. -/
structure Letter (b : (ℂ → X) → ℝ) : Prop where
  bound {f : ℂ → X} {L : ℝ≥0} (hf : LipschitzOnWith L f patch) :
    |b f| ≤ mapArea f patch
  closed
    {ι : Type} [Finite ι]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} (hp : M.Realizes g p)
    (F : S → X) {f : ι → ℂ → X} {L : ℝ≥0}
    (hf : FaceLip L f) (hF : ∀ i, EqOn (F ∘ p i) (f i) patch) :
    (∑' i, M.sign i * b (f i)) = (SurfaceEnergy.cost F).toReal - MeshGluing.charge g f

universe u

class Letters : Prop where
  get (X : Type u) [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] :
    ∃ b : (ℂ → X) → ℝ, Letter b

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
