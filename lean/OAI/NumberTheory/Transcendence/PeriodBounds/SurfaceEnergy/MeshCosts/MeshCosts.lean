module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SurfaceMeasures
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface

/-!
# Costs in triangle coordinates

*Arithmetic estimates* §C.8.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped ENNReal NNReal

namespace Form
variable {X : Type*} [MetricSpace X]

def faceJ (B : Form X) (neg : Bool) (g : ℂ → Op) (f : ℂ → X) : ℝ :=
  energy g f patch + if neg then -B.total f patch else B.total f patch

/-- Total on a triangulated piece, given the coordinate expressions.
In a bundle, use a compatible primitive and any choice of local frames. -/
def meshJ (B : Form X) {ι : Type} (M : Mesh ι) (g : Cloth ι)
    (f : ι → ℂ → X) : ℝ :=
  ∑' i, B.faceJ (M.neg i) (g i) (f i)

end Form

namespace MeshCosts
variable {X : Type*} [MetricSpace X]

/-- Local estimates on triangles (also with corners). -/
structure Faces (B : Form X) : Prop where
  integral {f : ℂ → X} {L : ℝ≥0} :
    LipschitzOnWith L f patch → IntegrableOn (B.beta f) patch
  bound {f : ℂ → X} {L : ℝ≥0} :
    LipschitzOnWith L f patch → |B.total f patch| ≤ mapArea f patch
  range {ι : Type} [Finite ι] (M : Mesh ι) {g : Cloth ι} {f : ι → ℂ → X} {L : ℝ≥0} :
    Cloth.Smooth g → FaceLip L f →
      B.meshJ M g f ∈ Icc 0 (2 * ∑' i, energy (g i) (f i) patch)

structure PrimitiveLaws (X : Type*) [MetricSpace X] [WSpace X] [Space X] : Prop where
  /-- Existence of a local primitive. -/
  get : ∃ B : Form X, B.Valid
  faces {B : Form X} : B.Local → Faces B
  /-- Agreement with closed totals (no smoothness assumption across seams). -/
  mesh
    {ι : Type} [Finite ι]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {B : Form X} (h : B.Valid)
    {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} (hp : M.Realizes g p)
    (f : S → X) {L : ℝ≥0} (hf : FaceLip L (fun i => f ∘ p i)) :
    ENNReal.ofReal (B.meshJ M g (fun i => f ∘ p i)) = SurfaceEnergy.cost f
  /-- Take the literal average over a finite group of symmetries. -/
  average {B : Form X} (h : B.Valid) (G : Subgroup (X ≃ᵢ X)) [Finite G]
    (hG : ∀ g : G, WMap g.1) :
    let C : Form X := ⟨fun f z => (∑' g : G, B.beta (g.1 ∘ f) z) / Nat.card G⟩
    C.Valid ∧ ∀ g : G, C.MapsTo C g.1

universe u

/-- Local primitive and recovery on closed surfaces. -/
class Tablet : Prop where
  wax (X : Type u) [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] : PrimitiveLaws X

end MeshCosts
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
