module

public import OAI.Yamabe.Continuation.MatterSign
import OAI.Yamabe.Continuation.MatterInvolution

namespace OAI

public section
namespace Yamabe.Continuation.PerturbedEquations
open Yamabe Manifolds Gauge Sobolev Monopole
open scoped Yamabe.NormedInstances

theorem outSign_involutive : Function.Involutive outSign :=
  CircleFixed.outSign_involutive

theorem outSign_fixed_iff (w : EquationFiber) : outSign w = w ↔ Spinor.charged w.2 = 0 :=
  CircleFixed.outSign_fixed_iff w

sobModels X E
variable [CompactSpace X] (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)]
  (m : ℕ) [HighOrder m]
include E

omit [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DimensionLEFour E]
    [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤]
    [CompactSpace X] [Fact (B.Regular ⊤)] E in
theorem outSign_smooth : (B.equationTarget.hom B.equationTarget).SmoothSection ⊤ (fun _ => outSign) :=
  CircleFixed.outSign_smooth B

theorem gaugeCircle_apply (z : Circle) (x : X) :
    gaugeCircle B m z x = SpinGaugeGroup.gauge (GaugeGroup.circle z) :=
  CircleFixed.gaugeCircle_apply B m z x

theorem gaugeCircle_injective [Nonempty X] : Function.Injective (gaugeCircle B m) :=
  CircleFixed.gaugeCircle_injective B m

theorem gaugeCircle_central (z : Circle) (g : SobolevGaugeGroup B m) :
    gaugeCircle B m z * g = g * gaugeCircle B m z :=
  CircleFixed.gaugeCircle_central B m z g

theorem gaugeCircle_noshift (z : Circle) :
    (configurationAction B m).shift (gaugeCircle B (m + 1) z) = 0 :=
  CircleFixed.gaugeCircle_noshift B m z

theorem cfgSign_apply (v : ConfigurationSpace B m) (x : X) :
    cfgSign B m v x =
      ((v x).1, Spinor.tri (v x).2 - Spinor.charged (v x).2) :=
  CircleFixed.cfgSign_apply B m v x

theorem cfgSign_involutive : Function.Involutive (cfgSign B m) :=
  CircleFixed.cfgSign_involutive B m

theorem cfgSign_fixed_iff (v : ConfigurationSpace B m) :
    cfgSign B m v = v ↔ ∀ x, Spinor.charged (v x).2 = 0 :=
  CircleFixed.cfgSign_fixed_iff B m v

theorem cfgSign_fixed_circle (v : Fixed (cfgSign B m)) (z : Circle) :
    (configurationAction B m).lin (gaugeCircle B (m + 1) z) v = v :=
  CircleFixed.cfgSign_fixed_circle B m v z

theorem freeLocus_split :
    freeLocus B m = trilinearLocus B m \ (Fixed (cfgSign B m) : Set (ConfigurationSpace B m)) :=
  CircleFixed.freeLocus_split B m

theorem eqSign_apply (v : OutputSpace B m) (x : X) : eqSign B m v x = outSign (v x) :=
  CircleFixed.eqSign_apply B m v x

theorem eqSign_involutive : Function.Involutive (eqSign B m) :=
  CircleFixed.eqSign_involutive B m

theorem eqSign_fixed_iff (v : OutputSpace B m) :
    eqSign B m v = v ↔ ∀ x, Spinor.charged (v x).2 = 0 :=
  CircleFixed.eqSign_fixed_iff B m v

theorem eqSign_fixed_circle (v : Fixed (eqSign B m)) (z : Circle) :
    (outputRepresentation B m).lin (gaugeCircle B (m + 2) z) v = v :=
  CircleFixed.eqSign_fixed_circle B m v z

end Yamabe.Continuation.PerturbedEquations

end

end OAI
