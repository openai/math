module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
public import OAI.NumberTheory.Langlands.DG.DMapH

/-!
# Mailing charges

Tiny seam for coefficient enlargement.
No authenticity in this file: just vocabulary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Enlarge

open DG CategoryTheory

variable {ι : Type} {L : Lab ι}

/-- Send a venue into another. No innocence expressed. -/
structure Mail (V : L.Venue) where
  room : L.Venue
  send : V.C ⟶ room.C

namespace Mail

def self (V : L.Venue) : Mail V := ⟨V, 𝟙 _⟩

variable {V : L.Venue} (m : Mail V)

/-- Read charge via the send. -/
abbrev restrict (ψ : m.room.C.Obj → ℂ) (x : V.C.Obj) := ψ (m.send.obj x)

end Mail

end Enlarge

end OAI.NumberTheory.Langlands.LatticeModifications
