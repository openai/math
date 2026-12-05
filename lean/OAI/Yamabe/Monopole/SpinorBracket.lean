module
public import OAI.Yamabe.Monopole.LiftedGaugeAdjoint
import OAI.Yamabe.Manifolds.Lie.MatrixAdjoint
import OAI.Yamabe.Manifolds.Lie.Bracket

namespace OAI

public noncomputable section
namespace Yamabe.Monopole.Spinor

open Manifolds

theorem act_bracket (x y : GaugeAlgebra) :
    act (GaugeAlgebra.bracket x y) = act x * act y - act y * act x := by
  have h := gaugeLift.dLie_ad x y
  rw [dLie_gaugeLift, Lie.ad_gl] at h
  exact h

theorem act_bracket_apply (x y : GaugeAlgebra) (v : Spinor) :
    act (GaugeAlgebra.bracket x y) v = act x (act y v) - act y (act x v) := by
  rw [act_bracket]
  rfl

theorem herm_bracket_apply (x y : GaugeAlgebra) (v : Spinor) :
    herm (GaugeAlgebra.bracket x y) v = act x (herm y v) - herm y (act x v) := by
  rw [herm_def, act_bracket_apply, smul_sub, herm_def, herm_def, act_smul]

end Yamabe.Monopole.Spinor

end

end OAI
