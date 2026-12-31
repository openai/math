module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Seat
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slot.Weight

/-!
# Opening a sticker on a slot
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Peak Rees Wall

variable {r : Roster} {S : Wall.Shape r}
    {I : Type} {M : Machine I} {x y : Pod S M} {v : Arena S M}

lemma Slot.opened {A : I → Tokens} {m} {E : Battery M} {c}
    {p : Duo x y v} {h} {q : Seat x y}
    (g : Slot v.wharf.st A m q.cost E c) (f : q.Fits p h) :
    (q.bracket (.word A E)).Open p h where
  swarm := g.swarm
  badge := ⟨m, g.swell.marked.badge⟩
  closed := (g.repad le_rfl _).swarm
  single := f.single
  left := f.left
  right := f.right

