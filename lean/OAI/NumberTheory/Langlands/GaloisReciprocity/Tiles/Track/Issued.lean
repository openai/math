module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Issue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.DeepLit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Supply
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Bright
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Round.Dark

/-!
# Tickets issued
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open Literal Logic.Langlands.Pulse Real


theorem issued [LiteralAPI] [DeepLit] {M : Mission} (sup : M.Supply)
    (laws : Band.Theorem) (pressure : Pressure) : Issuer M where
  good := sup.good
  redeem {_ _ d t shallow κ} r w := by
    obtain ⟨k,law⟩ := LiteralAPI.law M d
    have : Often (∃ S : Sheet M, S.Valid k t.W t.prec) := by
      pulse [r.valid] with v
      exact law.sheet v.box (by unfold Ticket.prec; linarith [v.box.pos])
    obtain ⟨S,good⟩ := Often.choose this
    by_cases c : shallow
    · obtain ⟨L,path⟩ := r.asphalt c sup laws
      exact r.bright pressure w law good path
    · obtain rfl := (r.deep c).1
      exact r.dark sup laws pressure w c law good

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
