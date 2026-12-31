module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Aurora.Aurora
public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.PostIso
public import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts.HeightFactsProof

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ED ArithmeticIntersections Arith WireSys Level

public theorem HeightSetup.aurora
    [Division] [Division.Laws] [PencilExtension.{0}] [HaveMotionSpectrum]
    [Resolutions] [BasedLifts] [BasedUniqueAPI] [BasedTestAPI] [HeightAPI]
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    (h : T.HeightSetup) :
    T.Aurora := by
  let := (h.setup full true).coherent
  have hs := (h.setup full true).scalar
  have valid (L : T.Level) (c) := L.D.sub.horiz_valid c (h.setup L c).form
  have flat (q : LieQuotient T.K) (c : Bool) : (lie q).stageHeight c = (lie q).height := by
    cases c
    · exact ((Valid.level q).motionSpectrum true).height
    · rfl
  refine ⟨fun _ _ => HeightFacts.holds (h.setup _ _), ?_, ?_, flat, ?_,
    h.rep_eq_any_stage, fun k _ _ => h.stage_intertwine k, ?_⟩
  · intro L M hle c c' hc
    exact Sub.exists_inclusion (h.quotient hle).sub_le hc (valid L c) (valid M c')
  · intro L M c c' i hi d _ A ha
    exact ⟨(Sub.based_similarity hs i).horiz ha, hi.hvec hs (valid L c) (valid M c') ha⟩
  · intro L c
    cases L with
    | lie q => exact (flat q c).ge
    | full =>
      have le : (⨆ q : LieQuotient T.K, (lie q).height) ≤
          (full : T.Level).stageHeight c :=
        iSup_le fun q => (flat q c).ge.trans (h.stage_le (le_full _) le_rfl)
      exact Submodule.topologicalClosure_minimal _ le (Sub.isClosed_height ..)
  · intro c
    apply (h.dense_lie_unary full c fun q => (flat q c).ge).mono
    rintro _ ⟨q, _, ha⟩
    exact ⟨q, ha⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
