module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill.Compact
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill.Wandering
public import OAI.NumberTheory.Langlands.BraidPrep
public import OAI.NumberTheory.Langlands.TowerSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.LevelTrace
public import OAI.NumberTheory.Langlands.ToProfile
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.OrbitsRestrict

/-!
Lens, projection of wandering points, and regularity of smooth profiles:
deductions from the observation, orbit and braid APIs.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Mill Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

omit [B.R.NeutralTensor] in
theorem Level.IsTape.profile_regular [B.Valid] [BraidPrepTheory]
    {q : LieQuotient T.K} {r} {t : Tape B.P r} {l : t.Label q.G} (hl : (Level.lie q).IsTape l)
    (A : Pattern (TimeGroup q.G)) (hA : A.IsProfile) : l.Regular A.toProfile := by
  obtain ⟨full, m, _, _, phase⟩ := (isTape_lie _).mp hl
  have hs : l.Speaks m := ⟨full, m, phase, Filter.Eventually.of_forall (fun _ => rfl)⟩
  have sm : IsGroupTest A.height :=
    (TimeGroup.cylTest_map_iff (ContinuousMonoidHom.id q.G) Function.surjective_id).mp
      hA.cylTest
  exact ((braidPrep hs).smooth (f := A.toProfile) sm).regular

variable [SecondCountableTopology T.K] (L : T.Level)

theorem Level.hasLens [B.R.Spot] [B.R.TraceKit] [Serre.Available.{0}] :
    HasLens L := by
  intro x d hd
  obtain ⟨w, hs, he⟩ := x.eval.exists_watch_trace hd
  refine ⟨w, fun N => congrFun he N, hs, ?_, ?_⟩
  · intro X Y f hf
    rw [he]
    exact x.strictAt_trace (hf.strictAt _) _
  · intro X Y f hf
    rw [he]
    exact x.obsRank_trace _ hd

theorem Level.gameProjects [B.Valid] [T.Valid] [HaveSpectrum] :
    Projects L := by
  intro M h x hx
  refine ⟨restrictPt h x, ?_, fun _ _ hp => (wsp_restrictPt _ _ hp).symm⟩
  exact mt (isCompact_orbit_restrictPt_iff h x).mp ((wandering_iff x).mp hx)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
