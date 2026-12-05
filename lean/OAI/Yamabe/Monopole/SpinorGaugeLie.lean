module
public import OAI.Yamabe.Monopole.SpinorGauge
public import OAI.Yamabe.Monopole.SpinorLiftLie
public import OAI.Yamabe.Monopole.GaugeGroupLie

namespace OAI

/-! # Derivative of the effective gauge action -/

public noncomputable section
namespace Yamabe.Monopole.Spinor

open Manifolds

theorem dLie_gauge : gauge.dLie = act := by
  have h : gauge.comp GaugeGroup.proj = gaugeLift := SmoothGroupHom.ext gauge_proj
  have e := gauge.dLie_comp GaugeGroup.proj
  rw [h, dLie_gaugeLift, GaugeGroup.dLie_proj] at e
  exact e.symm

theorem gauge_exp (x : GaugeAlgebra) :
    (gauge (Lie.exp GaugeGroup x)).toContinuousLinearMap = NormedSpace.exp (act x) := by
  rw [gauge.map_exp, dLie_gauge, Lie.exp_gl]

theorem act_injective : Function.Injective act := by
  rw [← dLie_gauge]
  exact gauge.injective_dLie gauge_injective

end Yamabe.Monopole.Spinor

end

end OAI
