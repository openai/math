/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Refine
public import OAI.NumberTheory.RankCircuits.Flags.ViewCompact
public import OAI.NumberTheory.RankCircuits.Flags.VolView
public import OAI.NumberTheory.RankCircuits.Archive.Lane
public import OAI.NumberTheory.RankCircuits.Rectangle.Sheets

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open NSA Growth Igneous Square HX
set_option synthInstance.maxSize 4096
variable (z : Archive)

/-! ## Compactness instances -/

instance : Fact (topS < Camp.main.G) := ⟨by trop⟩
instance : Fact (gS < Camp.main.G) := ⟨by trop⟩

example : Arena.BoxCompact (z.main.C.views topS) := inferInstance
example : Arena.BoxCompact (z.main.C.views gS) := inferInstance

/-! ## Sharp -/

abbrev Z : z.main.C.View topS :=
  (z.main.X hiSlot).volView topS (by trop)

abbrev Zg : z.main.C.View gS :=
  (z.main.X hiSlot).volView gS (by trop)

abbrev Zdrop : z.Z.Drop z.Zg :=
  z.Zg.drop (h := topS) (by trop)

/-! ## Main -/

abbrev stageView (s : Slot) : z.main.C.View gS :=
  (z.main.X s).volView gS (by trop)

@[legal] theorem legal_stageView : Legal z.stageView := by unfold stageView; legal

abbrev High := z.stageView hiSlot

end OAI.NumberTheory.RankCircuits.Archive
