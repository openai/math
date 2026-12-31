module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Central
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.CentralProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Final

/-!
# Central separation

Via translates.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open scoped Period.Canonical
open scoped ArithmeticGeometry.Langlands.Geo.Canonical

theorem centralSeparation : CentralSeparation := by
  have := translatesFar
  exact @centralProof _ _ _

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
