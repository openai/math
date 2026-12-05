module

public import OAI.Yamabe.Manifolds.LieIsometryTopology
public import OAI.Yamabe.Manifolds.BundleLinearEquivCharts

namespace OAI

/-! Real linear isometries are a Space, induced by GL. -/

@[expose] public section
noncomputable section
open Topology

namespace Yamabe.Manifolds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem continuous_isom_cle : Continuous (fun f : E ≃ₗᵢ[ℝ] F => (f : E ≃L[ℝ] F)) :=
  isEmbedding_clePair.continuous_iff.mpr <|
    continuous_isom.prodMk (continuous_isom.comp isometry_isom_symm.continuous)

theorem isInducing_isom_cle : IsInducing (fun f : E ≃ₗᵢ[ℝ] F => (f : E ≃L[ℝ] F)) :=
  IsInducing.of_comp continuous_isom_cle continuous_cle_coe isometry_isom.isEmbedding.isInducing

instance : Space (E ≃ₗᵢ[ℝ] F) := Space.induced _ continuous_isom_cle

instance : Unparameterized (E ≃ₗᵢ[ℝ] F) := ⟨fun _ _ => rfl⟩

end Yamabe.Manifolds

end

end

end OAI
