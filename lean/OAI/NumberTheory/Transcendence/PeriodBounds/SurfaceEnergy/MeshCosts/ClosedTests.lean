module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotals

/-!
# Weakening closed tests

Backing for Seal.converse (*Arithmetic estimates* C.16).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

/-- Verify closed-total agreement. If `small`, only need test on
connected surfaces without any edge identifications within a face. -/
def CheckClosed {X : Type*} [MetricSpace X] [WSpace X] [Space X]
    (b : (ℂ → Op) → (ℂ → X) → ℝ) (small : Bool) : Prop :=
  ∀ {ι : Type} [Finite ι]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} (_ : M.Realizes g p)
    (f : S → X) {L : ℝ≥0} (_ : FaceLip L (fun j => f ∘ p j)),
    (small = true → ConnectedSpace S ∧ ∀ e, (M.twin e).1 ≠ e.1) →
    ∑' j, M.sign j * b (g j) (f ∘ p j) =
      (SurfaceEnergy.cost f).toReal - ∑' j, energy (g j) (f ∘ p j) patch

class ClosedTests.{u} : Prop where
  expand
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {b : (ℂ → Op) → (ℂ → X) → ℝ}
    (congr : ∀ ⦃g⦄, Good g → ∀ ⦃f k : ℂ → X⦄ ⦃L : ℝ≥0⦄,
      LipschitzOnWith L f patch → EqOn f k patch → b g f = b g k) :
    CheckClosed b true → CheckClosed b false

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
