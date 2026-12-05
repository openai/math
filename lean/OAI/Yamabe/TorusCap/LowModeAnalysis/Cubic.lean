module

public import OAI.Yamabe.TorusCap.ComplexAdjoint.CubicData
public import OAI.Yamabe.TorusCap.LowModes.Action
import OAI.Yamabe.Monopole.SpinorGaugeAdjoint

namespace OAI

set_option autoImplicit false

namespace Yamabe.TorusCap.LowModeAnalysis
open Yamabe.Monopole

public theorem act_gauge (g : GaugeGroup) (z : ComplexAdjoint) (v : Spinor) :
    ComplexAdjoint.act (ComplexAdjoint.gauge g z) (Spinor.gauge g v) = Spinor.gauge g (ComplexAdjoint.act z v) := by
  rw [ComplexAdjoint.act_apply, ComplexAdjoint.act_apply, ComplexAdjoint.re_gauge, ComplexAdjoint.im_gauge,
    ← Spinor.gauge_act, ← Spinor.gauge_act, map_add, Spinor.gauge_smul]

public theorem lowModeTrilinear_gauge (g : GaugeGroup) (z : ComplexAdjoint) (w v : Spinor) :
    lowModeTrilinear (ComplexAdjoint.gauge g z) (Spinor.gauge g w) (Spinor.gauge g v) = lowModeTrilinear z w v := by
  rw [lowModeTrilinear_apply, ← ComplexAdjoint.act_apply, act_gauge, Spinor.omega_gauge,
    lowModeTrilinear_apply, ComplexAdjoint.act_apply]

public theorem lowModeCubic_gauge (g : GaugeGroup) (z : ComplexAdjoint) (w : Spinor) :
    lowModeCubic (ComplexAdjoint.gauge g z) (Spinor.gauge g w) = lowModeCubic z w :=
  congrArg Complex.re (lowModeTrilinear_gauge g z w w)

end Yamabe.TorusCap.LowModeAnalysis

end OAI

namespace OAI

set_option autoImplicit false

namespace Yamabe.TorusCap
open Yamabe.Monopole

public theorem ComplexAdjoint.act_gauge (g : GaugeGroup) (z : ComplexAdjoint) (v : Spinor) :
    ComplexAdjoint.act (ComplexAdjoint.gauge g z) (Spinor.gauge g v) = Spinor.gauge g (ComplexAdjoint.act z v) :=
  LowModeAnalysis.act_gauge g z v

public theorem lowModeTrilinear_gauge (g : GaugeGroup) (z : ComplexAdjoint) (w v : Spinor) :
    lowModeTrilinear (ComplexAdjoint.gauge g z) (Spinor.gauge g w) (Spinor.gauge g v) = lowModeTrilinear z w v :=
  LowModeAnalysis.lowModeTrilinear_gauge g z w v

public theorem lowModeCubic_gauge (g : GaugeGroup) (z : ComplexAdjoint) (w : Spinor) :
    lowModeCubic (ComplexAdjoint.gauge g z) (Spinor.gauge g w) = lowModeCubic z w :=
  LowModeAnalysis.lowModeCubic_gauge g z w

end Yamabe.TorusCap

end OAI
