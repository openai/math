module
public import OAI.Yamabe.Manifolds.Bundle.SpinorNorm
public import OAI.Yamabe.Monopole.DualityActionLaws

namespace OAI

/-! # Norms of sections -/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole

variable {X : Type} (B : Bundle X SpinGaugeGroup)

theorem isometric_gaugeAlgebraBundle : B.gaugeAlgebraBundle.Isometric := fun _ _ => SpinGaugeGroup.norm_adGauge _

theorem isometric_selfDualForms : B.selfDualForms.Isometric := fun _ _ => SpinGaugeGroup.norm_selfDual _

theorem isometric_antiSelfDualForms : B.antiSelfDualForms.Isometric := fun _ _ => SpinGaugeGroup.norm_antiSelfDual _

theorem isometric_equationTarget : B.equationTarget.Isometric :=
    B.isometric_selfDualForms.sum B.isometric_negativeSpinors

end Yamabe.Manifolds.Bundle

end

end OAI
