module

public import OAI.NumberTheory.Langlands.OC.Local
import OAI.NumberTheory.Langlands.OC.LocalProof
import OAI.NumberTheory.Langlands.OC.GlobalClosure
import OAI.NumberTheory.Langlands.BoxBoundClosure

/-!
Producer for LocalAPI
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

theorem localAPI : LocalAPI := by
  let := pathAPI
  let := boxBound
  exact localProof

end OAI.NumberTheory.Langlands.OC
