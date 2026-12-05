module

public import OAI.Yamabe.TorusCap.BoundaryHolonomyConnection
public import OAI.Yamabe.TorusCap.BoundaryFieldSliceData
public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
import OAI.Yamabe.TorusCap.BoundaryFieldSliceCalculus
import OAI.Yamabe.Manifolds.Form.Linearity
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.TorusFlat

namespace OAI

/-! Curl of the connection one-form of a trace. -/

public section
namespace Yamabe.TorusCap

open Set Manifolds Monopole
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

lemma dr_sliceConnection {u : Tor3 → TangentialFiber} (hu : Smooth 1 u) (y : Tor3) (i j : Fin 3) :
    exteriorDerivative (fun x => Alternating.of1 (sliceConnection u x)) y ![Hexagonal.e i, Hexagonal.e j] =
      (sliceDerivative i u y).connection j - (sliceDerivative j u y).connection i := by
  have tb : tangentBundle Tor3 = 1 := tangentBundle_torus
  have hs : ((tangentBundle Tor3).hom 1).SmoothSectionWithin 1 (sliceConnection u) univ y := by
    rw [tb]
    exact hu.clm sliceConnectionLinear y
  have calcD (p q) :
      sliceDerivative p (fun x => sliceConnection u x (Hexagonal.e q)) y = (sliceDerivative p u y).connection q := by
    simpa only [sliceConnection_e, TangentialFiber.connectionComponent_apply] using sliceDerivative_clm hu (TangentialFiber.connectionComponent q) p y
  rw [exteriorDerivative, exteriorDerivativeWithin_of1_apply (mem_univ _) uniqueDiffOnLeaves_univ hs, tb]
  exact congrArg₂ (· - ·) (calcD i j) (calcD j i)

end Yamabe.TorusCap

end

end OAI
