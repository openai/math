module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Count
public import OAI.NumberTheory.RankCircuits.Bard.Hearthstone
public import OAI.NumberTheory.RankCircuits.Dynamo.ToStrike

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open Arena Harp Hearth Sync Dynamo Tunnel ScaleSeq

variable [PlaceAPI]
  [SQ.Passage] (z : Archive) [z.Ukulele] [z.RichHarp] [z.Printer] [z.Weld]
variable (cleans : z.ClearHarp z.seed)
include cleans

variable {z} in
theorem Fired.stringOn {r t p d X} (h : z.Fired p d X) (u : d.Has r t) :
    z.StringOn r t X :=
  ⟨cleans.trail h.output, Node.railed h.output,
    (Fired.stageRow h u).recital⟩

theorem harp_hasStrike : z.harp.HasStrike z.seed z.motionPlay := by
  intro p f c r t X k h u d x _ τ v
  have n := Fired.stringOn cleans h ((Tag.has_burn ..).mpr u)
  have a : TickSpan gS τ := by rcases v with rfl|rfl <;> trop only
  refine ⟨z.drains_knock,(n.knock x a).recital.inTune,?_⟩
  rintro rfl
  exact reverb_coarse n d k k.wick_mem a rfl

theorem harp_toStrike : z.harp.ToStrike z.seed z.motionPlay := by
  intro p c r t X k h d s
  have n : z.StringOn r t X := Fired.stringOn cleans h (by simp)
  have a : TickSpan gS Zoom.delta := by trop only
  exact reverb_sharp n d k k.wick_mem a rfl s

theorem finale :
    z.harp.Tuned z.motionPlay z.seed ∧
    z.harp.HasStrike z.seed z.motionPlay ∧
    z.harp.ToStrike z.seed z.motionPlay :=
  ⟨z.harp_tuned,z.harp_hasStrike cleans,z.harp_toStrike cleans⟩

end Archive
end OAI.NumberTheory.RankCircuits
