module

public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Clutching.ChargeLattice
public import OAI.Yamabe.Clutching.QuaternionPowers
public import OAI.Yamabe.RoundSphere.Transition
public import OAI.Yamabe.Monopole.SpinAxes
public import OAI.Yamabe.Manifolds.Bundle.Combined

/-!
# Local data for clutching insertions

One solder form and one flat coordinate patch serve for every charge. Each bundle is identified
with the zero-charge bundle away from the center of the patch.
-/

namespace OAI

@[expose] public section

namespace Yamabe.Index

open Manifolds Monopole RoundSphere Clutching
open Set Filter Topology

venue X E4
variable [CompactSpace X] [Boundaryless X]
variable (X)

structure ClutchingInsertion where
  P : Bundle X SO4
  θ : Solder X E4
  B (k : Fin 3 → ℤ) : Bundle X SpinGaugeGroup
  solder : P.SmoothSolder ⊤ θ
  regular (k) : (B k).Regular ⊤
  rotationBundle_eq (k) : (B k).rotationBundle = P
  charge (k) : Clutching.charge θ.orient (B k).adjointGaugeBundle = ofTriple k
  zero_charge_bundle : ∃ S : Bundle X Spin4, S.Regular ⊤ ∧ B 0 = S.push SpinGaugeGroup.spin
  e : E4 → X
  e' : X → E4
  f : X → SpinGaugeGroup
  g : (Fin 3 → ℤ) → X → SpinGaugeGroup
  chart_inverse (z) : LocalInverseAt ⊤ e e' z
  frame (k) : (B k).SmoothFrameOn ⊤ f (range e)
  gauge (k) : (B k).GaugeOn (B 0) ⊤ (g k) {e 0}ᶜ
  transition (k) {z} (hne : z ≠ 0) :
    g k (e z) * f (e z) =
      f (e z) * SpinGaugeGroup.gauge (GaugeGroup.proj (clutchLift k (RoundSphere.unitQuaternion z)))
  flat_near_center : ∀ᶠ z in 𝓝 0, ∀ v,
    θ (e z) (diff e z v) = SpinGaugeGroup.rotRep (f (e z)) v

end Yamabe.Index

end

end OAI
