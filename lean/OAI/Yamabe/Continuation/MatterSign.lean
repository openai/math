module

public import OAI.Yamabe.Continuation.Involution
public import OAI.Yamabe.Gauge.ConfigurationAction
public import OAI.Yamabe.Monopole.SpinorBlocks
public import OAI.Yamabe.Monopole.QuaternionGroup
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups

namespace OAI

/-!
# Involutions defining the fixed locus

The circle in the gauge group acts, in particular the involution at -1 acts.
The involution leaves everything except charged spinors fixed.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Continuation.PerturbedEquations
open Yamabe Manifolds Gauge Sobolev Monopole
open scoped Yamabe.NormedInstances

def outSign : EquationFiber →L[ℝ] EquationFiber :=
  (ContinuousLinearMap.id ℝ _).prodMap (Spinor.tri - Spinor.charged)

sobModels X E

variable [CompactSpace X] (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)]
  (m : ℕ) [HighOrder m]

/-- Circle of constant gauges. -/
def gaugeCircle : Circle →G SobolevGaugeGroup B m :=
  letI : Nonempty (Circle →G SobolevGaugeGroup B m) := ⟨1⟩
  Classical.epsilon fun c : Circle →G SobolevGaugeGroup B m => ∀ z x, c z x = SpinGaugeGroup.gauge (GaugeGroup.circle z)

def cfgSign : ConfigurationSpace B m →L[ℝ] ConfigurationSpace B m :=
  (configurationAction B m).lin (gaugeCircle B (m+1) (-1))

def eqSign : OutputSpace B m →L[ℝ] OutputSpace B m :=
  (outputRepresentation B m).lin (gaugeCircle B (m+2) (-1))

end Yamabe.Continuation.PerturbedEquations

end

end

end OAI
