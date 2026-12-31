module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Core
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.ClosureStep
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Gateway
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Ballast
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Home
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Final
import OAI.NumberTheory.Langlands.PNT.ClosureSharpChebotarev
import OAI.ArithmeticGeometry.Langlands.WeilHeightClosure
import OAI.NumberTheory.Langlands.ContactSumClosure
import OAI.NumberTheory.Langlands.EN.Env.EnvFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.PackingClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Closure
import OAI.NumberTheory.Langlands.RatClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.LocalClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.ArchiveClosure

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open ArithmeticGeometry.Langlands

open scoped Period.Canonical

attribute [local instance]
  weilHeightFacts EN.Env.proved PNT.sharpChebotarev localContactSum
  Sparse.packingAPI geoRatAPI

private theorem combine : CoreTheorem ∧ FarTheorem := by
  apply core_step manifest (channel Sight.sight (Sparse.sparse Incidence.incidence)) home
  exact localAPI _ libraryClash

theorem coreTheorem : CoreTheorem := by
  exact combine.1

theorem farTheorem : FarTheorem := by
  exact combine.2

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
