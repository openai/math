module
public import OAI.Yamabe.TorusCap.DiskBundle.Shift
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Monopole.Equation
public import OAI.Yamabe.Monopole.GaugeMoment

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle
open Yamabe.Manifolds Yamabe.Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

/-- Ordinary equations on the cigar cap. -/
def equation (p : Slope) : Equation DiskBundle where
  solderForm := coframe p
  rotationConnection := alpha p
  prescription _ := Spinor.moment

theorem equation_theta (p : Slope) : (equation p).solderForm = coframe p := rfl

theorem equation_rx (p : Slope) (x : DiskBundle) :
    (equation p).prescription x = Spinor.moment := rfl

end Yamabe.TorusCap.DiskBundle

end

end

end OAI
