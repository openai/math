module

public import OAI.Yamabe.Fredholm.IsolatedSolutions
public import OAI.Yamabe.Gauge.SobolevOrder
public import OAI.Yamabe.Gauge.ConfigurationAction
public import OAI.Yamabe.Fredholm.LieSubgroups
public import OAI.Yamabe.Gauge.ActionOperations
public import OAI.Yamabe.Manifolds.MeasuredManifold

namespace OAI

/-!
# Restricting the Sobolev gauge group

Use this restriction even for the uncut case (`S = Set.univ`).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Fredholm
open Set Filter Topology Manifolds Sobolev Monopole Gauge
open scoped Yamabe.NormedInstances

venues X E
variable [DimensionLEFour E] [Boundaryless X] [CompactSpace X]

section
variable (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] (S : GaugeCondition X)

/-- The open subgroup of Sobolev gauges given by a cut.
Characterization `mem_cutSubgroup` under `IsOpenGaugeCondition`. -/
def cutSubgroup : OpenSubgroup (SobolevGaugeGroup B (gaugeOrder+2)) :=
  @Classical.epsilon (OpenSubgroup _) ⟨⊤⟩ fun H => ∀ g : SobolevGaugeGroup B (gaugeOrder+2), g ∈ H ↔ g.val ∈ S

def cutConfigurationAction : AffineAction (cutSubgroup B S) (ConfigurationSpace B (gaugeOrder+1)) :=
  (configurationAction B (gaugeOrder+1)).pull (cutSubgroup B S).inclG

def cutOutputRepresentation : SmoothRepresentation (cutSubgroup B S) (OutputSpace B gaugeOrder) :=
  (outputRepresentation B gaugeOrder).pull (cutSubgroup B S).inclG

end

/-- Sobolev gauge saturation of the chosen smooth solutions. -/
def sobolevLocus (q : Equation X) (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)]
    (S : GaugeCondition X) (W : Configuration X → Prop) : Set (ConfigurationSpace B (gaugeOrder+1)) :=
  {x | ∃ c, SolutionSet q B c ∧ W c ∧
    ∃ g, x = (cutConfigurationAction B S).act g (toConfigurationSpace B (gaugeOrder+1) c)}

end Yamabe.Fredholm

end

end

end OAI
