module

public import OAI.Yamabe.Manifolds.BundleLinearEquivTopology
public import OAI.Yamabe.Manifolds.Space.Smoothness

namespace OAI

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Yamabe.Manifolds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

instance : Space (E ≃L[ℝ] F) :=
  Space.induced clePair continuous_clePair

instance : Unparameterized (E ≃L[ℝ] F) := ⟨fun _ _ => rfl⟩

end Yamabe.Manifolds

end

end

end OAI
