module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SignedBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SurfaceTriangulation
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# SurfaceValidity: assembly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

theorem SurfaceValidity.of_prerequisites [MeshGluing.Principle.{u}] [FlagTests.{u}] [Wash.{u}] : SurfaceValidity.{u} where
  valid {X} _ _ _ _ _ _ _ {B} h := {
    toLocal := h.toLocal
    closed := by
      intro S _ _ _ _ _ _ f hf
      obtain ⟨ι,ff,⟨w⟩⟩ := FlagTests.window.{u} (q := @id S)
        (fun x => ⟨.refl S, mem_univ x, rfl⟩) Function.surjective_id contMDiff_id
      have g := FlagTests.throughId w h.toLocal hf ((Wash.bills h.toLocal).hasPasteId hf).1
      obtain ⟨hp,hq⟩ := FlagTests.props.{u} w
      obtain ⟨_,lip⟩ := FlagTests.lip w hf
      exact g.total.trans (h.accept hp f lip fun i _ hz => congrArg f (hq.eq i hz).symm)
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
