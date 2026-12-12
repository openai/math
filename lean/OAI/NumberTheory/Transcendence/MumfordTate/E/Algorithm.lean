module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.AlgorithmA
public import OAI.NumberTheory.Transcendence.MumfordTate.E.AlgorithmTheorem
import OAI.NumberTheory.Transcendence.MumfordTate.E.Expression

/-! # Theorem E algorithm via theorem A -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Deep

public theorem AlgorithmTheorem.assemblyStep [AbsoluteComparison] [AlgorithmA] :
    AlgorithmTheorem :=
  (AlgorithmA.eAlgorithm comparisonPP).algorithm
    (AlgorithmA.geometricAlgorithm comparisonPP).algorithm
    (AlgorithmA.geometricAlgorithm comparisonPP).byPeriod

end OAI.NumberTheory.Transcendence.MumfordTate.E
