module

public import OAI.Yamabe.Monopole.Configurations
public import OAI.Yamabe.Manifolds.Bundle.MixedConnections

namespace OAI

/-!
# Mixed regularity of configurations
-/

@[expose] public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle

open Yamabe Monopole

variable {X E : Type}
  [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Z : Type} [TopologicalSpace Z] [Space Z]

/-- Mixed regularity of a family of raw configurations. -/
def MixedConfigWithin (B : Bundle X SpinGaugeGroup) (n : ℕ∞) (m : ℕ)
    (c : Z → Configuration X) (s : Set Z) (z : Z) (x : X) : Prop :=
  B.adjointGaugeBundle.MixedConnectionWithin n m (fun w => (c w).A) s z x ∧
  B.positiveSpinors.MixedSectionWithin n m (fun w => (c w).v) s z x

abbrev MixedConfig (B : Bundle X SpinGaugeGroup) (n : ℕ∞) (m : ℕ)
    (c : Z → Configuration X) (z : Z) (x : X) : Prop :=
  B.MixedConfigWithin n m c Set.univ z x

attribute [jet_goal c 2] MixedConfigWithin
attribute [jet_abbrev] MixedConfig

end Yamabe.Manifolds.Bundle

end

end OAI
