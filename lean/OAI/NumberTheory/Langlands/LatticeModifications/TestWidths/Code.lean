module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.TrayStock

/-!
# The same tester-code from matching tray histories

Code of a test depends only on tray series, palette and width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TestWidths

open PIT Supply Stereo

def code {I : Type} (t : Roster I) (F : Face) (w : Qty) : Sticker I where
  bag i := (t.mark F i).word ∪ (t.lane i).bar 5 1 0 w
  mark := t.mark F
  fare := w

end OAI.NumberTheory.Langlands.LatticeModifications.TestWidths
