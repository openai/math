module

public import OAI.Yamabe.TorusCap.DiskBundleTubeData
public import OAI.Yamabe.TorusCap.DiskBundle.Orientation
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Manifolds.Tube.CollarOrientation
public import OAI.Yamabe.Manifolds.TorusOrientation
public import OAI.Yamabe.Manifolds.Bundle.OrthogonalAction
public import OAI.Yamabe.Monopole.SpinAxes

/-!
Solder and metric on DiskBundle; frame change on collar.
We use the trivial SO(4)-bundle. Both on DiskBundle and on ambient extension,
the collar parametrization is positive, the metric on the collar is flat,
and the solder differs from Hex's by the rotation `shift`.
-/

namespace OAI

@[expose] public noncomputable section
namespace Yamabe.TorusCap

open Fredholm Manifolds Monopole DiskBundle
open scoped Yamabe.NormedInstances

structure CoframeIdentities : Prop where
  sm_rot01SO {n} : Smooth n rot01SO
  sm_shift {n} (p) : Smooth n (shift p)

  orient_coframe (p) : Solder.orient (coframe p) = orient
  goodVB {n} (p) : Solder.Regular 1 n (coframe p)
  good {n} (p) : (1 : Bundle DiskBundle SO4).SmoothSolder n (coframe p)
  metric {n} (p) : Riemannian.SmoothMetric n (Solder.metric (coframe p))
  orient_ambient (p) : Solder.orient (ambient p) = orientAmbient
  goodVB_ambient {n} (p) : Solder.Regular 1 n (ambient p)
  good_ambient {n} (p) : (1 : Bundle _ SO4).SmoothSolder n (ambient p)
  metric_ambient {n} (p) : Riemannian.SmoothMetric n (Solder.metric (ambient p))

  pull_val (p) : Solder.pull val (ambient p) = coframe p
  pull_tube {p z} (hz : z ∈ (tube p).domain) :
    Solder.pullWithin (tube p) (tube p).domain (coframe p) z =
      Solder.rotate (fun v => shift p (v.2 1)) Hexagonal.frame z
  metric_tube {p z} (hz : z ∈ (tube p).domain) :
    Riemannian.pullWithin (tube p) (tube p).domain (Solder.metric (coframe p)) z =
      Solder.metric Hexagonal.frame z
  tube_pos (p) : (tube p).Oriented orient threeTorusOrientation

  pull_collar (p) {z} (hz : 3 / 5 ≤ (reverseRadius z).1) :
    Solder.pull (markedPolar p ∘ reverseRadius) (ambient p) z =
      Solder.rotate (fun v => shift p (v.2 1)) Hexagonal.frame z
  metric_collar (p) {z} (hz : 3 / 5 ≤ (reverseRadius z).1) :
    Riemannian.pull (markedPolar p ∘ reverseRadius) (Solder.metric (ambient p)) z =
      Solder.metric Hexagonal.frame z
  collar_pos (p) {z} (hz : 3 / 5 ≤ (reverseRadius z).1) :
    ((Orientation.prod Orientation.real threeTorusOrientation) z).Pos orientation (diff (markedPolar p ∘ reverseRadius) z)

end Yamabe.TorusCap

end

end OAI
