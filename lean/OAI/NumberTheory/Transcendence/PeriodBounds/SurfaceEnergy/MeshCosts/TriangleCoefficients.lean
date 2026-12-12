module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ClosedTests

/-!
# Triangle coefficients

*Arithmetic estimates* §C.8 stronger converse. Compared to `Seal.converse`,
**no** need to assume even a single regular cut (of a triangle)
for this interpretation! Only need:
* operation on maps,
* area bound for Euclidean triangle only,
* sum agreement on closed assemblies.

Use in conjunction with `ClosedTests`: in particular even just testing
on connected closed assemblies with each edge paired outside
its own face.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

class RefinementLaw : Prop where
  represent
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {b : (ℂ → Op) → (ℂ → X) → ℝ}
    (congr : ∀ ⦃g⦄, Good g → ∀ ⦃f k : ℂ → X⦄ ⦃L : ℝ≥0⦄,
      LipschitzOnWith L f patch → EqOn f k patch → b g f = b g k)
    (flat : ∀ ⦃f : ℂ → X⦄ ⦃L : ℝ≥0⦄,
      LipschitzOnWith L f patch → |b (fun _ => 1) f| ≤ mapArea f patch)
    (closed : CheckClosed b false) :
    ∃ B : Form X, B.Valid ∧
      ∀ ⦃g : ℂ → Op⦄, Good g → ∀ ⦃f : ℂ → X⦄ ⦃L : ℝ≥0⦄,
        LipschitzOnWith L f patch → b g f = B.total f patch

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
