/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rocket.Receiver
public import OAI.NumberTheory.RankCircuits.Crystal.Motorway

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX Arena Harp Dynamo
set_option synthInstance.maxSize 4096
variable (z : Archive)


section

/-- Listening in main cold. -/
def stageHarp (s : Slot) : Instrument z.E (z.stageView s) :=
  Instrument.receive le_rfl (fun i => z.stageOp s (play (noteLine i)))

lemma stage_note_apply (s i X) :
    (z.stageHarp s).note i X =
      (z.stageOp s (play (noteLine i)) X).owe X (-gS.res (offset i)) :=
  Instrument.receive_note ..

end

variable [PlaceAPI]

/-- Listening in a pool. -/
def poolHarp (s : Slot) : Instrument z.E (z.Pool s) :=
  Instrument.receive le_rfl (fun i => z.poolAct s (play (noteLine i)))

lemma pool_note_apply (s i X) :
    (z.poolHarp s).note i X =
      (z.poolAct s (play (noteLine i)) X).owe X (-gS.res (offset i)) :=
  Instrument.receive_note ..

end OAI.NumberTheory.RankCircuits.Archive
