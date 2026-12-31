module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameOutlook
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Coherence
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FramePositive
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ScalesDegree.Translate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure

/-!
# Closure: positive outlook

Assumes Division spine and tower height setup. No-loss on passing to
completion for Lie levels left as hypothesis.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED ArithmeticIntersections.Arith

public theorem outlook_proved [Division] [Division.Laws] [PencilExtension.{0}]
    {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level) (h : T.HeightSetup)
    (same : ∀ q : LieQuotient T.K, (lie q).height ≤ (lie q).stageHeight false) :
    L.Outlook := by
  let := heightAPI
  let := ResolutionAPI.proved_false
  let := BasedLifts.proved
  let := BasedUniqueAPI.proved
  let := BasedTestAPI.proved
  exact L.positive h ((h.setup L false).scales.translate_rank
    (L.D.sub.horiz_valid false (by simp))) same

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
