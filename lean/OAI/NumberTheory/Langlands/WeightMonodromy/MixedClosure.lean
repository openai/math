module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.WeightMonodromy.MixedModels.Mixed
import OAI.NumberTheory.Langlands.WeightMonodromy.Mixed.MixedProof
import OAI.NumberTheory.Langlands.WeightMonodromy.ExactClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.ComparisonMore
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped Period.Canonical LocalWD.Canonical
open scoped ArithmeticGeometry.Langlands.Geo.Canonical

theorem mixedModels : MixedModels := by
  exact @Mixed.mixed_proof _ _ uniformModels Exact.auxiliary Exact.extra

end OAI.NumberTheory.Langlands.WeightMonodromy
