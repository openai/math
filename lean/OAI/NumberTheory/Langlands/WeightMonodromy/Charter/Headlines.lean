module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Statement
import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.ReliableClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.ComparisonProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.PolygonProof
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Main
import OAI.NumberTheory.Langlands.WeightMonodromy.ExactLocalCompatibility
import OAI.NumberTheory.Langlands.WeightMonodromy.HodgeBounds

/-! # A, B and C in one theorem -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter

set_option autoImplicit false
universe u

open scoped Period.Canonical LocalWD.Canonical ArithmeticGeometry.Langlands.Geo.Canonical

public theorem headlines : Statement.{u} := by
  have := weightMonodromy
  have := exactLocalCompatibility
  have := hodgeAPI
  exact fun p _ => ⟨library p, reliable p, fun _ _ _ => ⟨purity, compatibility, hodge⟩⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter
