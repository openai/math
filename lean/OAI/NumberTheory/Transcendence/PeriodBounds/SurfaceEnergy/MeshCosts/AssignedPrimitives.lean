module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshPrimitive
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.TriangleSymmetry

/-!
# Minting a coin
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

theorem Mint.of_prerequisites [DyadicDensities.{u}] [InvariantDensities.{u}] [PlanarExtension.{u}] : Mint.{u} where
  make h := by
    obtain ⟨B,hB,ht⟩ := DyadicDensities.extract h
    obtain ⟨C,hC,e⟩ := PlanarExtension.extend (InvariantDensities.fit hB)
    refine ⟨C, ⟨hC, ⟨?_,?_⟩⟩, fun a f hf => (e hf).trans (ht a f hf)⟩
    · intro f L hf
      rw [old, e ⟨_,hf⟩]
      exact hB.bound hf
    · intro _ _ _ _ _ _ _ _ _ hp F _ _ hf hF
      rw [← hB.closed hp F hf hF]
      exact tsum_congr fun i => congrArg _ (e ⟨_,hf i⟩)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
