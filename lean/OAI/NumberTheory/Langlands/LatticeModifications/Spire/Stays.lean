module

public import OAI.NumberTheory.Langlands.LatticeModifications.Spire

/-!
# Reading a pose in the spire

A convenient way of reading the raw site at an occurrence on either
slot separately or both slots, before applying any prices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Spire

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {Y : ℕ → S.QuakeShape} {v : Venue l Y}
  (s : Spire l)

/-- False for the left slot; true for the right slot. -/
def slot (side : Bool) : ℕ :=
  if side then s.y else s.x

lemma slot_mem (d) : s.slot d ∈ s.slots := by
  cases d
  · exact s.x_mem
  · exact s.y_mem

namespace Stays
variable {s} (h : s.Stays v) {Z : Finset ℕ}

include h in
lemma at_slot (d) : v.quake (s.slot d) = s.q := by
  cases d
  · exact h.x
  · exact h.y

def single (side : Bool) (m : s.slot side ∈ Z) (P : v.Pose Z) : s.q.Pair :=
  castPair (h.at_slot side) (P.pair ⟨_,m⟩)

/-- Raw site pair of a pose at these slots. -/
def both (e : Z = s.slots) (P : v.Pose Z) : s.q.Pair × s.q.Pair :=
  (h.single false (e.symm ▸ s.slot_mem _) P, h.single true (e.symm ▸ s.slot_mem _) P)

lemma both_slots (P : v.Pose s.slots) : h.both rfl P = (h.left P,h.right P) := rfl


lemma single_restrict (side) {E : Finset ℕ} (inc : Z ⊆ E) (m : s.slot side ∈ Z)
    (P : v.Pose E) :
    h.single side m (P.restrict inc) = h.single side (inc m) P := rfl

end Stays
end OAI.NumberTheory.Langlands.LatticeModifications.Spire

