module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Gate
public import OAI.NumberTheory.RankCircuits.Harp.Radiate
public import OAI.NumberTheory.RankCircuits.Harp.Transmit
public import OAI.NumberTheory.RankCircuits.Rocket.Radiator

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open Arena Dynamo Harp Hearth ScaleSeq
variable (z : Archive) [z.Ukulele] [z.PitchEngine] [z.Printer]

theorem radiator_proof [z.Weld] : z.Radiator := by
  intro p d w X Y h ε hε
  exact (z.broadcast_score h.ok).radiate (z.venue_gate h) w h.eq hε

end Archive
end OAI.NumberTheory.RankCircuits
