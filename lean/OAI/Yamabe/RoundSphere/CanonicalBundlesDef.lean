module

public import OAI.Yamabe.Manifolds.Bundle.TransitionFunctions
public import OAI.Yamabe.Clutching.QuaternionPowers
public import OAI.Yamabe.RoundSphere.RoundGeometry
public import OAI.Yamabe.Manifolds.Bundle.Combined
public import OAI.Yamabe.Manifolds.MeasuredManifold

namespace OAI

set_option autoImplicit false

/-! Canonical bundles with prescribed clutch on the sphere. -/

@[expose] public section
noncomputable section

namespace Yamabe.RoundSphere

open Manifolds Monopole Clutching
open Set Filter Topology

venue X E4
variable {P : Bundle X SO4}

namespace RoundGeometry

variable (r : RoundGeometry P)

/-- Overlap coordinate with values in Sp1. -/
def eqQuat (x : X) : Sp1 := unitQuaternion (r.positiveChart.inv x)

/-- Simple factor bundle. -/
def simple (k : ℤ) : Bundle X Sp1 :=
  .clutch r.positiveChart.region (fun x => r.eqQuat x ^ (-k))

variable (n : Fin 3 → ℤ)

/-- Product gauge bundle, with strictly trivial circle factor. -/
def gauge : Bundle X CoveringGaugeGroup :=
  .clutch r.positiveChart.region (clutchLift n ∘ r.eqQuat)

/-- Canonical combined bundle. -/
def canonical : Bundle X SpinGaugeGroup :=
  r.spinBundle.spinCombine ((r.gauge n).push GaugeGroup.proj)

/-- Canonical frame on positive stereographic chart. -/
def canonicalBall (_n : Fin 3 → ℤ) (x : X) : SpinGaugeGroup :=
  SpinGaugeGroup.spin (r.frame_pos x)

/-- Canonical frame on negative stereographic chart. -/
def canonicalExterior (x : X) : SpinGaugeGroup :=
  SpinGaugeGroup.proj (r.frame_neg x, GaugeGroup.proj (clutchLift n (r.eqQuat x))⁻¹)

end RoundGeometry

end Yamabe.RoundSphere

end

end

end OAI
