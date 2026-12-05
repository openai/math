module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Manifolds.Bundle.ParallelTransport
public import OAI.Yamabe.Monopole.GaugeGroupLie

namespace OAI

/-!
# Effective gauge holonomy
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

/-- Gauge transport in a globally split frame. Path is taken from 0 to 1,
composition later-on-left. -/
abbrev holonomy (A : X → TangentFiber X →L[ℝ] GaugeAlgebra) (γ : ℝ → X) : GaugeGroup :=
  (1 : Bundle X GaugeGroup).parallelTransport A γ

end Yamabe.Localization.Holonomy

end

end

end OAI
