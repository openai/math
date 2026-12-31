module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScreenLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.ClientDance
import OAI.NumberTheory.Langlands.LatticeModifications.Carnival
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Pas.Dance.Shake
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof

/-! # The spectator performance criterion -/

namespace OAI.NumberTheory.Langlands.LatticeModifications
open PIT

set_option backward.isDefEq.lazyProjDelta false
attribute [local instance] Rollout.tools

namespace PIT.Folio.Client

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
  (c : F.Client L m A)
  [F.U.CI] [CanvasLaw] [CastLaw]

lemma done {b} (s : F.bill.Production L b) : c.Show := by
  have v := s.valid
  have a := v.acoustic m
  obtain ⟨d⟩ := c.dance v a s.toSetup
  refine ⟨d.play, ⟨d.revel v,d.cue,d.plays v a,?_⟩, ⟨d.pair⟩, d.displays⟩
  intro _ _ w hw
  exact d.shake (c.tracks v.toCorrect) a (c.runs v) c.spans w hw (c.choreography s.toSetup)

end PIT.Folio.Client

public theorem screenLaw [CanvasLaw] [CastLaw] : ScreenLaw where
  go s := Folio.screening_of_show (fun c => c.done s)

end OAI.NumberTheory.Langlands.LatticeModifications
