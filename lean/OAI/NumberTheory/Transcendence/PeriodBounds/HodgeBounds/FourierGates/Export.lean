module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Transpose
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.FormulaTests

/-!
# Exporting all the tests

More specifications of the deterministic amended PP tests.
Includes a convenient criterion for packing format: at the full
`Job` coefficient budget on primitives, tests (nonempty systems)
have stitched budget `exportBudget`. `dabs`: applying the tag
cost bound also with the actual tags on the actual variables.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HodgeEstimate

open OAI.NumberTheory.Transcendence.Schanuel Presentation TensorArrays VolumeComparison Puiseux

variable {K : Type} [Field K] [NumberField K] [ExpressionTests]

def addOn (M : ℕ) := Real.log ((rows M : ℝ)^2)

def exportBudget (M : ℕ) {e : Bool → ℕ+} (s : GrowthBudget K e) :=
  (s.dilate (inflation M)).puff (addOn M)

abbrev marked (c : HodgeEstimate K) (v i) :
    (c.r.columns c.a c.w i (c.wye v).keel.C).Ink :=
  (c.wye v).keel.dabs (c.cable.layout tick i)

abbrev closeUp (t : Regatta Bool K) := stitch t.M t.Y t.T.block

structure Export (c : HodgeEstimate K) : Prop extends c.Charges where
  transpose : c.Transpose
  fit : c.r.Fit c.a c.w c.amp c.d c.M
  dabs v i : (c.marked v i).portLayout.rad ≤ tick i * (HodgeEstimate.tags c.M * c.k)
  stitched i s : c.j.Carries i s →
    ∀ v u, (exportBudget c.M s).Holds (closeUp (c.label v i u))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HodgeEstimate

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open VolumeComparison

/-- Deterministic reduction from a common-input certificate to tests,
at §13 job format. -/
class KTestReduction : Prop extends AmplifiedTests where
  send [ExpressionTests] {K : Type} [Field K] [NumberField K] (c : HodgeEstimate K) : c.Export

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
