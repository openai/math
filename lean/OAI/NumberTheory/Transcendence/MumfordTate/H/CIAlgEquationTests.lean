module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIExceptionSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCohomSpec
import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgLiftAction
import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCriterion

/-! Equation tests assembly (used to treat exceptional formats). -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

theorem EquationTests.assemblyStep [CICohom] : EquationTests where
  jac f := f.jacobian_criterion
  of_residue f := f.good_iff_residue.mpr
  lift hm hd _ _ hf hw g :=
    Eqns.lift_iff_equal_degree hd (CICohom.cohom hm hf) (CICohom.cohom hm hw) g

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
