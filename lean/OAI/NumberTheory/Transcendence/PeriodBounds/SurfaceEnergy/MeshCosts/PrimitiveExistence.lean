module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FiniteAverages
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitivePullback

/-!
# The tablet
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

theorem Tablet.of_prerequisites
    [Letters.{u}] [Mint.{u}] [SurfaceValidity.{u}] [BoundaryRecovery.{u}] [CuspComparison.{u}]
    [Scale.{u,u}] [Satin.{u}] [FieldRecovery.Arch.{u,u}] [MeshGluing.Principle.{u}] :
    Tablet.{u} where
  wax X := {
    get := by
      obtain ⟨B,h⟩ := minted X
      exact ⟨B,SurfaceValidity.valid h⟩
    faces := as_faces
    mesh := by
      intro _ _ _ _ _ _ _ _ h _ _ _ hp F _ hf
      exact (BoundaryRecovery.coin h).accept hp F hf (fun _ _ _ => rfl)
    average := by
      intro B h G _ hw C
      constructor
      · change (mingle (fun g : G => before B g.val)).Valid
        refine SurfaceValidity.valid (Coin.mingle fun g => ?_)
        rw [before_eq]
        exact (draws_one g.val.isometry).coin (hw g) (BoundaryRecovery.coin h)
      · intro g s f _ _
        refine Filter.Eventually.of_forall fun z => ?_
        dsimp [C]
        exact congrArg (· / _) ((Equiv.mulRight g).tsum_eq (fun i : G => B.beta (i.val ∘ f) z))
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
