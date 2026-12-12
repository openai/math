module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Armory.Key
public import OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Spec

/-!
# Link to swap construction (paper 6)

To connect upstream, it will suffice to supply loop gates in
the form of membership in `Loop.GatePrimitives` for the class
of primitives coming from curves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

/-- The key obstruction for any comparison that's a rational
projection of one equipped with loops admitting gates (actually, we
only ask that loops come by repetitions from some primitives endowed
with gate availability). -/
def GateKeyFromArm : Prop :=
  KeyFromArm Loop.GatePrimitives

end OAI.NumberTheory.Transcendence.CurvePeriods
