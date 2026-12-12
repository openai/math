module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Spec
public import OAI.NumberTheory.Transcendence.CurvePeriods.Armory.ArcPrimitives

@[expose] public section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

/-- Loop gate theorem (paper 6 §§i23–i27; here formulated for arms with
the shared arc property, proved separately from geometric existence).
Every primitive arm coming with arithmetic and analytic arcs
supplies loop gates, also after repetition. -/
def ArcLeGate : Prop := ArcPrimitives.Le GatePrimitives

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
