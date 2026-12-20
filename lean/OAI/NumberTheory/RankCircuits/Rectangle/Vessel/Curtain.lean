/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Prune
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Carry
public import OAI.NumberTheory.RankCircuits.Rectangle.HotPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

lemma note_mask (f : IPred (z.k.fin p)) (s) :
    z.Note s (z.prune (z.placeFlag f)) (z.mask f) := by
  have n := z.note_one (p := p) s
  have m := z.note_zero (p := p) s
  astd with n m
  intro c
  dsimp [Atlas.prune]
  split
  · exact n c
  · exact m c

variable {s t : Slot} {a b : Mode}

lemma carry_mask (hp : z.Has p) (hs : z.Live s) (ha : z.Valid a)
    (f : IPred (z.k.fin p)) (U) : (z.carry s p a a (z.mask f)).image U ≤ U := by
  have h := z.cruise_note hp hs ha ha (z.note_mask f s) (z.prune_sends ..)
  exact h.paints.prunes h.source U

end Boat
end OAI.NumberTheory.RankCircuits.Square
