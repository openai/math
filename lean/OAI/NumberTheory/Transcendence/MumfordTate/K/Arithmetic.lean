module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.K.ArithmeticDefs

/-! # Arithmetic intersection via theorem G -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.K

open Groups.RSys Deep

public theorem ArithmeticIntersection.assemblyStep
    [AbsoluteComparison] [G.ModelReady] [G.ReadyComparison] [IntersectionTheory.{0}] :
    ArithmeticIntersection := by
  intro K _
  have := G.ModelReady.ready comparisonPP
  have := G.ReadyComparison.comparing comparisonPP
  apply Pred.GenericCategory.hasIntersection
  exact {
    toTensorClosed := comparisonPP.established.tens K
    generic _ _ _ X hx := (comparisonPP.comparison X hx).generic
  }

end OAI.NumberTheory.Transcendence.MumfordTate.K
