module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Localization.HolonomyDef
public import OAI.Yamabe.Monopole.GaugeCoverSmooth

namespace OAI

/-!
# Lifted gauge holonomy
-/

@[expose] public section

noncomputable section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Holonomy
open Manifolds Monopole
open Set

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gauge transport in the universal cover. As with `hol`, in a globally
split frame; the choice of frame matters even up to conjugacy because
a winding change of frame can contribute a deck translation. -/
abbrev liftedHolonomy (A : X → TangentFiber X →L[ℝ] GaugeAlgebra) (γ : ℝ → X) : UniversalGaugeCover :=
  (1 : Bundle X UniversalGaugeCover).parallelTransport A γ

end Yamabe.Localization.Holonomy

end

end

end OAI
