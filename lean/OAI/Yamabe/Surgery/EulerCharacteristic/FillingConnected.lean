module

public import OAI.Yamabe.Surgery.ExceptionalCap.Filling
public import OAI.Yamabe.FourSphere
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import OAI.GeometricTopology.SphereRecognition.EulerCharacteristic
import OAI.Yamabe.Surgery.EulerCharacteristic.ArcFillingConnected
import OAI.Yamabe.Surgery.TorusSurgery.OperationConnected
import OAI.Yamabe.Manifolds.AtlasMathlib
import OAI.Yamabe.Surgery.EulerCharacteristic.Blocks
import OAI.Yamabe.Surgery.EulerCharacteristic.DoubleSurgery

namespace OAI

set_option autoImplicit false

namespace Yamabe.Surgery.ExceptionalCap

open EulerCharacteristic
open scoped ContDiff Manifold

@[instance] public theorem euler_connected : ConnectedSpace filledManifold :=
  operation.isMarking.connectedSpace surgery_good TorusSurgery.thin_corner

private lemma eulerCharacteristic_two : AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ filledManifold 2 :=
  via_surgeries blocks.value

/-- The simply connected filling is a topological four-sphere by its Euler characteristic. -/
public theorem recognize : SimplyConnectedSpace filledManifold →
    Nonempty (filledManifold ≃ₜ Yamabe.Sphere4) := by
  intro _
  let e := (Rn.vec 4).toContinuousLinearEquiv
  let := Manifolds.charted filledManifold e
  have : IsManifold (𝓡 4) ∞ filledManifold := Manifolds.charted_isManifold filledManifold e
  exact GeometricTopology.SphereRecognition.homeomorphic_of_euler eulerCharacteristic_two

end Yamabe.Surgery.ExceptionalCap

end OAI
