module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Choir.Listening
public import OAI.NumberTheory.RankCircuits.Bard.Finale
public import OAI.NumberTheory.RankCircuits.Bard.Radiator
public import OAI.NumberTheory.RankCircuits.Harp.HarpRich

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
set_option synthInstance.maxSize 4096
open Square Igneous NSA
variable [PlaceAPI] [SQ.Passage]

open Tunnel
variable [Rails]
open Igneous.Freeze

/-- Activation from the indicated data, in particular the printer. -/
theorem concert_flare [VF.Producer] (z : Archive) [z.Ukulele]
    [z.Printer] [z.PrinterOK] [z.Weld] [z.Lacquer]
    (cleans : z.ClearHarp z.seed)
    (forte : z.Forte)
    (screen : z.Gobo (actorTag z.E) z.seed)
    (visible : ∀ (s : Slot) (l : Low s) (x : z.Cast), z.Visible l (z.Zdrop (z.enact x))) :
    Nonempty (Flare z) := by
  have := z.richHarp
  have : z.Airtime := {
    emission := z.radiator_proof
    screen := visible _
  }
  obtain ⟨t,s,u⟩ := z.finale cleans
  exact z.listen forte screen t s u

end OAI.NumberTheory.RankCircuits.Archive
