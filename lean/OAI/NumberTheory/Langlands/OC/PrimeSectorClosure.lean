module

public import OAI.NumberTheory.Langlands.OC.PrimeSector
import OAI.NumberTheory.Langlands.OC.PrimeLaw
import OAI.NumberTheory.Langlands.OC.PrimeAct.PrimeSlot
import OAI.NumberTheory.Langlands.OC.GlobalClosure
import OAI.NumberTheory.Langlands.OC.LocalClosure
import OAI.NumberTheory.Langlands.BoxBoundClosure

/-!
Prime action exact-sector closure.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


open PrimeAct

theorem havePrimeSector : HavePrimeSector := by
  let := pathAPI
  let := boxBound
  let := localAPI
  constructor
  intro B _ _ _ _ s r T p _ level
  let : ∀ n (v : Key T p n), (v.place B).Central := level
  exact ⟨_, glue_law T p r, glue_slots r⟩

end OAI.NumberTheory.Langlands.OC
