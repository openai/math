module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayPairTheorem.AwayPair
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayPairProof
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped Period.Canonical LocalWD.Canonical

theorem awayPairTheorem : AwayPairTheorem := by
  exact @awayPair_proof _ awayComparison weightTheorem

end OAI.NumberTheory.Langlands.WeightMonodromy
