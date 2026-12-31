module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Config

/-!
# Two-workspace role compatibility
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open ArithmeticShtukas.Galley Emission Filter

variable {S : Store.{0}}

/-- Extra layout role compatibility. Either side's seeds can be packed
with both testers and we still have room. We do *not* require the two
testers to have disjoint roles, nor the two seed supplies. -/
structure RoomSplit (A B : Layout S) : Prop where
  disjoint : Disjoint (A.rolesSeed ∪ B.rolesSeed) (A.rolesTest ∪ B.rolesTest)
  room : Layout.Frequent ((A.rolesSeed ∪ B.rolesSeed) ∪ (A.rolesTest ∪ B.rolesTest))ᶜ

variable {K : Ac.{0}} [Tensor K] {I : Type} {T : Theme I} {x : Years K T}

/-- Extra role compatibility along the frame. -/
def Config.Apart (h : Config x) (U : UFrame I) : Prop :=
  ∀ᶠ i in U.f, RoomSplit (h.A i) (h.B i)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
