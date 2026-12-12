module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SignedPieces

/-!
# Boundary law
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

/-- For two maps on a triangle mesh, common seam data up to compatible
symmetries. -/
def BoundaryDependence {X : Type u} [MetricSpace X] (B C : Form X)
    {ι : Type} (M : Mesh ι) (f k : ι → ℂ → X) : Prop :=
  (∀ e ∈ M.rim, ∀ t ∈ Icc (0 : ℝ) 1, f e.1 (M.side e t) = k e.1 (M.side e t)) ∧
  ∀ e, e ∉ M.rim →
    ∃ g : X → X, Isometry g ∧ B.MapsTo B g ∧ C.MapsTo C g ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      f e.1 (M.side e t) = g (f (M.twin e).1 (M.side (M.twin e) (1 - t))) ∧
      k e.1 (M.side e t) = g (k (M.twin e).1 (M.side (M.twin e) (1 - t)))

class Hoop : Prop where
  law {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {B C : Form X} (h : B.Valid) (h' : C.Valid)
    {ι : Type} [Finite ι] {M : Mesh ι} {f k : ι → ℂ → X} {L R}
    (hf : FaceLip L f) (hk : FaceLip R k) (hb : BoundaryDependence B C M f k) :
    signed B M f - signed B M k = signed C M f - signed C M k

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
