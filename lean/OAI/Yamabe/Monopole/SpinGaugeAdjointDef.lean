module
public import OAI.Yamabe.Monopole.SpinGauge
public import OAI.Yamabe.Manifolds.Lie.Adjoint
public import OAI.Yamabe.Monopole.GaugeGroupLie

namespace OAI

public section
noncomputable section
namespace Yamabe.Monopole.SpinGaugeGroup
open Yamabe.Manifolds
open scoped InnerProductSpace

abbrev adGauge : SpinGaugeGroup →G (GaugeAlgebra ≃L[ℝ] GaugeAlgebra) :=
    (Lie.Ad AdjointGaugeGroup).comp adj

theorem adGauge_apply (x : SpinGaugeGroup) : adGauge x = (Lie.Ad AdjointGaugeGroup) (adj x) := rfl

end Yamabe.Monopole.SpinGaugeGroup

end

end

end OAI
