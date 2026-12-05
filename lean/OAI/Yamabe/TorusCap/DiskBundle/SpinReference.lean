module
public import OAI.Yamabe.TorusCap.DiskBundle.Basic
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Monopole.ConfigurationFiber
public import OAI.Yamabe.Monopole.TorusLieCoord

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle
open Yamabe.Manifolds Yamabe.Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

/-- Reference connection in global disk bundle frame. -/
def referenceConnection (t : TorusAngles) : DiskBundle → TangentFiber DiskBundle →L[ℝ] GaugeAlgebra :=
  let da : (ℂ × ℝ × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ _ _
  fun _ => da.smulRight ((-(2 * Real.pi)) • TorusAngles.lie t)

def referenceConfiguration (t : TorusAngles) : Configuration DiskBundle :=
  Configuration.pair (referenceConnection t) 0

theorem referenceConfiguration_A (t : TorusAngles) :
    (referenceConfiguration t).A = referenceConnection t := rfl

theorem referenceConfiguration_v (t : TorusAngles) : (referenceConfiguration t).v = 0 := rfl

theorem referenceConnection_apply (t : TorusAngles) (x : DiskBundle) (v : ℂ × ℝ × ℝ) :
    referenceConnection t x v = v.2.1 • ((-(2 * Real.pi)) • TorusAngles.lie t) := rfl

end Yamabe.TorusCap.DiskBundle

end

end

end OAI
