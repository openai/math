module

public import OAI.NumberTheory.Langlands.PMeter.PartialBasic

/-!
# Images of partial meters

Image under a set map, in particular specialization. May not exist if
joins not preserved. `Image`, `image`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.PMeter

variable {S : Type*} [MeasurableSpace S]

section

variable {α β : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    [Lattice β] [BoundedOrder β] [Ranked β]

def Image (m : PMeter α S) (f : α → β) : Prop :=
  ∃ n : PMeter β S, ∀ s, n.cell s = f (m.cell s)

open Classical in
def image (m : PMeter α S) (f : α → β) : PMeter β S :=
  if h : m.Image f then h.choose else ⊥

theorem Image.cell {m : PMeter α S} {f : α → β} (h : m.Image f) (s : Set S) :
    (m.image f).cell s = f (m.cell s) := by
  rw [image, dite_eq_left h]
  exact h.choose_spec s

theorem Image.carrier {m : PMeter α S} {f : α → β} (h : m.Image f) :
    (m.image f).carrier = f m.carrier := h.cell _

end

end OAI.NumberTheory.Langlands.PMeter
