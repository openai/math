module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Partial
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Graft
import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.FinalQ
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.FRep.Geom
import OAI.NumberTheory.Langlands.FRep.LocalFrob

/-!
Number field conclusion.
-/

public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open scoped Period.Canonical
open scoped LocalWD.Canonical ArithmeticGeometry.Langlands.Geo.Canonical

theorem numberFieldConclusion : NumberFieldConclusion := by
  have := FRep.indFrobAPI
  have := FRep.indGeomAPI
  have := goodPrimeTheorem
  have := awayTheorem
  intro F _ _ p _ X
  exact numberFieldConclusion_of_Q @dyadicOverQ X

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
