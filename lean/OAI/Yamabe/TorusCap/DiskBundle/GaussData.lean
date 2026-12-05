module

public import OAI.Yamabe.TorusCap.DiskBundleCoframeData
public import OAI.Yamabe.Manifolds.Solder.FrameConnection

namespace OAI

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.TorusCap

open Fredholm Manifolds Monopole DiskBundle
open scoped Real Yamabe.NormedInstances

def DiskBundle.alphaAmbient (p : Slope) : Connection (ℂ × CoreTorus) SO4 :=
  fun w => (omega01 p w).smulRight gen01

structure GaussianCurvatureIdentities : Prop where
  dr_gen01 : OrthogonalAction.actionDerivative SO4 E4 gen01 = firstPlaneGenerator

  sm_omega01 {n} (p) : Smooth n (omega01 p)
  omega01_radial (p w) (t : ℝ) : omega01 p w (t • w.1,0) = 0
  alpha_tube {p z} (hz : z ∈ (tube p).domain) (v) :
    Connection.pullWithin (tube p) (tube p).domain (alpha p) z v = (-2 * π * v.2 1) • gen01

  lc (p) : Solder.leviCivita (1 : Bundle DiskBundle SO4) (coframe p) = alpha p
  curvature (p w u v) :
    (1 : Bundle DiskBundle SO4).curvature (alpha p) w ![u,v] =
      (-gauss p (radius (val w)) * area01 (coframe p w u) (coframe p w v)) • gen01
  scalar (p w) : (Solder.metric (coframe p)).scalar w = 2 * gauss p (radius (val w))

  lc_ambient (p) : Solder.leviCivita (1 : Bundle _ SO4) (ambient p) = alphaAmbient p
  curvature_ambient (p w u v) :
    (1 : Bundle _ SO4).curvature (alphaAmbient p) w ![u,v] =
      (-gauss p (radius w) * area01 (ambient p w u) (ambient p w v)) • gen01
  scalar_ambient (p w) : (Solder.metric (ambient p)).scalar w = 2 * gauss p (radius w)

end Yamabe.TorusCap

end

end OAI
