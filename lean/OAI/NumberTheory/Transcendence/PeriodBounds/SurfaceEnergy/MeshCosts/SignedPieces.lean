module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshCosts

/-!
# Primitive law on triangulated pieces

*Arithmetic estimates* §C.8. See also `Tablet`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh Filter
open scoped Topology NNReal

/-- Total signed contribution. -/
def signed {X : Type*} (B : Form X) {ι : Type} (M : Mesh ι) (f : ι → ℂ → X) : ℝ :=
  ∑' j, M.sign j * B.total (f j) patch

universe u

structure PieceLaw (X : Type*) [MetricSpace X] [WSpace X] [Space X] : Prop where
  /-- Closed-surface area bound, also stated without reference to a primitive. -/
  closed
    {ι : Type} [Finite ι]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} (hp : M.Realizes g p)
    (f : S → X) {L : ℝ≥0} (hf : FaceLip L (fun j => f ∘ p j)) :
    SurfaceEnergy.cost f ≠ ⊤ ∧
    |(SurfaceEnergy.cost f).toReal - ∑' j, energy (g j) (f ∘ p j) patch| ≤
      ∑' j, mapArea (f ∘ p j) patch
  /-- Primitive law for any triangulated piece (see `Faces.range` for nonnegativity). -/
  piece
    {B : Form X} (h : B.Valid)
    {ι : Type} [Finite ι] (M : Mesh ι) {f : ι → ℂ → X} {L : ℝ≥0} (hf : FaceLip L f) :
    |signed B M f| ≤ (∑' j, mapArea (f j) patch)
    ∧ signed B M.rev f = -(signed B M f)
    ∧ (∀ g, B.meshJ M g f = (∑' j, energy (g j) (f j) patch) + signed B M f)
  /-- Changing the map relative boundary. -/
  change
    {B C : Form X} (h : B.Valid) (h' : C.Valid)
    {ι : Type} [Finite ι] {M : Mesh ι} (g : Cloth ι) {f f' : ι → ℂ → X} {L L' : ℝ≥0}
    (hf : FaceLip L f) (hf' : FaceLip L' f') (hM : M.Fits f) (hM' : M.Fits f')
    (hbd : ∀ e ∈ M.rim, ∀ t ∈ Icc (0 : ℝ) 1, f e.1 (M.side e t) = f' e.1 (M.side e t)) :
    B.meshJ M g f - B.meshJ M g f' = C.meshJ M g f - C.meshJ M g f'

class SignedPieces : Prop where
  wraps (X : Type u) [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] : PieceLaw X

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
