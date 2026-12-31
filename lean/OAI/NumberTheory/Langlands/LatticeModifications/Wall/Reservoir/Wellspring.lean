module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flume
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Aquifer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI

/-! The aquifer prescribing geometric ordinary ledgers. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir
open scoped Flume

variable [Flume]

def wellspring : Aquifer where
  claim {_ _ A} ν L := A.Forge ∧ L = A.belt ν

lemma wellspring_valid (h : ∀ {R} (S : Shape R), S.HingeAPI) : wellspring.Valid := by
  intro R S
  have := h S
  by_cases hs : S.RankOne
  · filter_upwards [Shape.HingeAPI.forge hs] with A h _ ν hν
    exact ⟨_,⟨h,rfl⟩, h.paid hν.toBalanced, fun X w => by rw [h.gross hν.toBalanced,hν.total,one_mul]⟩
  · exact .of_forall fun _ e => (hs e).elim

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir
