module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Minimality
public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.DegreeEstimate
import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.ThreeTerms
import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.HeightMachine
import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.GenusTest
import OAI.NumberTheory.Vojta.Unbounded.Four.Necessity.ForcedCurves
import OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.CurveEstimate

/-! # Four-term exception from the linear forms bound -/

namespace OAI.NumberTheory.Vojta.Unbounded

open Four

public theorem minimalException_of_forms {d} (forms : LinearForms.UniformFormsBound d) :
    MinimalFourTermException ∧ DegreeBound (fun n => d 3 4 (HigherAbc.prec 3 n)) := by
  have := functionFieldTheory
  have := heightMachine
  have := LowGenus.classification
  have tr : Triple := triple (absoluteTriple_of_computableExceptionalDegree
    (computableExceptionalDegree_of_forms forms (n := 2) le_rfl))
  exact minimalException_of_curveBounds (suff tr) necessity
    (initial (computableExceptionalDegree_of_forms forms (by decide))) LowGenus.test_iff

end OAI.NumberTheory.Vojta.Unbounded
