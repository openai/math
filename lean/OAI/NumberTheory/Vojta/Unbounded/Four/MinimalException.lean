module

public import OAI.NumberTheory.Vojta.Unbounded.Four.ExceptionOfHeightBounds
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

namespace OAI.NumberTheory.Vojta.Unbounded

open Four

/-- The smallest four-term exceptional locus and computability of its equations. -/
public theorem minimal_four_term_exception :
  (∀ c : ℝ, 1 < c → Smallest c) ∧ CanCompute toQbar bad :=
  (minimalException_of_forms LinearForms.uniformFormsBound).1

namespace Four

/-- A degree bound for the exceptional curves. -/
public theorem curve_degree_bound :
    DegreeBound (fun n => LinearForms.JetCount.exceptionalDegree 3 4 (HigherAbc.prec 3 n)) :=
  (minimalException_of_forms LinearForms.uniformFormsBound).2

end Four

end OAI.NumberTheory.Vojta.Unbounded
