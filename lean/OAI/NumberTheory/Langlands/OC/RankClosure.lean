module

public import OAI.NumberTheory.Langlands.OC.Rank
import OAI.NumberTheory.Langlands.OC.RankProof
import OAI.NumberTheory.Langlands.OC.WireClosure
import OAI.NumberTheory.Langlands.OC.WindowProof
import OAI.NumberTheory.Langlands.OC.GlobalClosure
import OAI.NumberTheory.Langlands.BoxBoundClosure

/-!
Producer for `RankAPI`.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


theorem rankAPI : RankAPI := by
  let := pathAPI
  let := boxBound
  let := wireAPI
  let := proveWinAPI
  exact proveRankAPI

end OAI.NumberTheory.Langlands.OC
