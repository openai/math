module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Degree
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBoundOfObstruction
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.WittPolynomial
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.SavingsBound
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Nonexistence
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadicalBound

/-!
# Linear forms and joint radical bounds

The Witt-polynomial estimate controls the degree of one exceptional equation.
Probe savings and the finite obstruction then give a linear-forms bound
with one constant for every number field. Applying it to marked lines
gives the joint radical estimate used in the Jacobian argument.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms

public theorem uniformFormsBound : UniformFormsBound JetCount.exceptionalDegree :=
  uniformFormsBound_of_listObstruction JetCount.wittPolynomialBound
    ProbePlan.savingsBound FiniteObstruction.listObstruction

public theorem jointRadicalBound : JointRadicalBound :=
  JointRadicalBound.of_forms uniformFormsBound

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
