module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.DeepLit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Supply
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.SummitCore
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Issued
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Angle
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Long
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Fast

/-!
# Templates for the three scalar transfers
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open Literal Logic.Langlands.Pulse Real


theorem transfers [LiteralAPI] [DeepLit] [CornerAPI] [FrameAPI]
    {M : Mission} (sup : M.Supply) (laws : Band.Theorem) (pressure : Pressure) :
    Transfers M := by
  have i := issued sup laws pressure
  exact ⟨i.pack_transfer,i.pack_chain,i.pack_corner _⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
