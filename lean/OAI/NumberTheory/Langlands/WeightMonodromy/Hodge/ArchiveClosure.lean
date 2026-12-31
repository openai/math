module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.LibraryFile
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Rules
import OAI.NumberTheory.Langlands.SondeFlare
import OAI.NumberTheory.Langlands.SondeWake
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board.Swept
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.ClashConflict
import OAI.NumberTheory.Langlands.BayProof
import OAI.NumberTheory.Langlands.EN.Screen.GuardLimit
import OAI.NumberTheory.Langlands.BTProb.ProbLimitClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe.ProbePole
import OAI.NumberTheory.Langlands.EN.SortTheorem.SortFinal
import OAI.NumberTheory.Langlands.EN.UltraClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.Geometry.Langlands.SmoothingClosure
import OAI.ArithmeticGeometry.Langlands.CutRepClosure
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.NumberTheory.Langlands.Panel.EvalClosure
import OAI.NumberTheory.Langlands.Panel.Session.SessionClosure
import OAI.NumberTheory.Langlands.Panel.Session.SessionFrameClosure

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open ArithmeticGeometry.Langlands Geometry.Langlands
open EN Sight

private lemma station [UltraResults] (sm : SmoothingAPI.{0}) : StationAPI where
  rig C u deck := by
    obtain ⟨T⟩ := C.well.exists_tank u
    refine Nonempty.map (fun H => ⟨T, H, deck⟩) ?_
    let := Screen.limitTheory
    let := BTProb.hasLimits
    exact Patchbay.Head.nonempty sm (unitScale.D u) (fun n => (C.cab n).solid.to_guard)

private lemma Sonde.archive [Env] [UltraResults] [PatchTheorem] [StationAPI]
    [Panel.BookAPI] [Panel.EvalAPI] [Panel.Session.API] [Panel.Session.Moves]
    [Panel.Session.FrameAPI] [SortTheorem] [CutRepAPI] [ProbeAPI] [AudioAPI]
    {p : ℕ} [Fact p.Prime] {B : Blocks p} {t : Run} {J : ℕ} {i : Fin B.r}
    (S : Sonde B t J i) :
    Nonempty (Archive (trialRules p) B t i J) := by
  suffices h : S.broad.desk.Crosswind S.center.desk (trialRules p) i S.grade
      (S.cue S.W) (frameSum (S.cue S.W)) from h.exists_archive
  exact {
    ds := S.broad.sound
    es := S.center.sound
    centerOK := S.centerOK
    jensen := S.compare
    norm_grade := (S.C.active.contraction_fall S.K).radius_le
    static_grade z l a := (S.broad.grades_static S.center S.K l a).pairing_fall z
    wake := S.wake _
    persist hw := by
      refine ⟨S.cue S.v, ?_, (S.there hw).cue_support⟩
      intro j z
      exact (S.broad.grades_helper (S.helperPatch j.1) _ _ S.center S.K
        (S.here.full_H _).full ((S.there hw).full_H _).full).pairing_fall z
  }

private lemma audio : AudioAPI where
  micRay := by
    intro _ p _ B t J C Z _ z d n h f x
    funext y
    unfold Cabinet.ray Crew.micRay
    rw [Probe.ray_eq (C.probe n h f) _ _ (Audio.joint (t.UnitCell p n) (B.iu J)) rfl,
      Crew.probe_actor]

attribute [local instance]
  ultraResults SortTheorem.proved cutRepAPI
  Panel.bookAPI Panel.evalAPI Panel.Session.api Panel.Session.moves Panel.Session.frameAPI
  audio Probe.probeAPI

public theorem libraryClash [Env] (p : ℕ) [Fact p.Prime] :
    ClashAPI Library.arsenal (trialRules p) := by
  let := patchTheorem
  let := station smoothingAPI
  refine ClashAPI.of_archived _ _ ?_
  rintro B t ⟨ε, small, book⟩ i J
  let scroll (n) := Classical.choice (book n J i)
  exact Sonde.archive ⟨ε, small, fun n => (scroll n).cabinet, fun n => (scroll n).file,
    fun n => (scroll n).jensen⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
