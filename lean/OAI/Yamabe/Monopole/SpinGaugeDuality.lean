module
public import OAI.Yamabe.Monopole.SpinGaugeAdjointDef
public import OAI.Yamabe.Monopole.DualityRepresentations

namespace OAI

/-!
# Spin and gauge actions on adjoint-valued self-dual and anti-self-dual forms
-/

@[expose] public section
noncomputable section
namespace Yamabe.Monopole.SpinGaugeGroup
open Yamabe.Manifolds
open scoped Yamabe.NormedInstances

def selfDual : SpinGaugeGroup →G
    (DualityComponents GaugeAlgebra ≃L[ℝ] DualityComponents GaugeAlgebra) :=
    DualityComponents.rotMap.comp (rot.prod adGauge)
def antiSelfDual : SpinGaugeGroup →G
    (DualityComponents GaugeAlgebra ≃L[ℝ] DualityComponents GaugeAlgebra) :=
    DualityComponents.rotMapAnti.comp (rot.prod adGauge)

theorem selfDual_apply (k : SpinGaugeGroup) : selfDual k = DualityComponents.rotMap
    (rot k, adGauge k) := rfl
theorem antiSelfDual_apply (k : SpinGaugeGroup) : antiSelfDual k = DualityComponents.rotMapAnti
    (rot k, adGauge k) := rfl

end Yamabe.Monopole.SpinGaugeGroup

end

end

end OAI
