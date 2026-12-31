module

public import OAI.NumberTheory.Langlands.PrimeAct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
import OAI.NumberTheory.Langlands.OC.PrimeLaw
import OAI.NumberTheory.Langlands.OC.OrdinaryLands
import OAI.NumberTheory.Langlands.OC.GlobalClosure
import OAI.NumberTheory.Langlands.OC.LocalClosure
import OAI.NumberTheory.Langlands.BoxBoundClosure

/-!
PrimeAct proof using the grouping theorem.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


theorem primeActProof [∀ R : Arith, R.GroupingKit] : HavePrimeAct := by
  let := pathAPI
  let := boxBound
  let := localAPI
  exact {
    lands := fun r F => r.lands_prime F
    exists_prime := by
      intro B _ _ _ s r T p _
      have h : B.Ordinary := ⟨s,⟨r⟩⟩
      let : ∀ n (v : PrimeAct.Key T p n), (v.place B).Central :=
        fun _ v => Classical.choice (h.central v.pl)
      exact ⟨_, PrimeAct.glue_law T p r⟩
  }

end OAI.NumberTheory.Langlands.OC
