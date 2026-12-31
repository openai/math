module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Inlet
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Track.Swapping.Gallop
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Track.PeerProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Outpost.FinishWalk
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TurnSignal
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun.SunEarn

/-!
Wire low sea obligations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable [Serre.Available.{0}]

theorem peerPrinciple : PeerPrinciple :=
  fun w z _ =>
    Track.peer w.toAdjusted w.wealth (Track.Swapping.swaps w.toAboard w.horizontal z)

theorem inletLaw : InletLaw :=
  fun w _ =>
  ⟨w.outpost.runs,w.outpost.pulse,fun a _ _ => a.emits w.outpost⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
