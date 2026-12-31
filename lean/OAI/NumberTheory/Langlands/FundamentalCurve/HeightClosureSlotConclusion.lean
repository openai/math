module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotConclusion.SlotConclusion
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HeightClosureHeightSlot
import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts.HeightFactsProof
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotSetup.SetupHeight
import OAI.NumberTheory.Langlands.FundamentalCurve.TransformAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

open ED

public theorem slotConclusion [Division] [Division.Laws] [PencilExtension.{0}] :
    SlotConclusion := by
  let := Arith.BasedTestAPI.proved
  let := Arith.Resolutions.proved
  let := Arith.BasedLifts.proved
  let := Arith.BasedUniqueAPI.proved
  let := heightAPI
  let := heightSlotAPI
  let := TransformAPI.proved
  let := OptimizationAPI.proved
  intro R _ P L t G _ _ _ _ _ _ _ _ l m full ph s hs c hf
  obtain ⟨t, ok⟩ := phase_transform ph full c hf
  have h := ph.slotSetup full
  refine ⟨HeightFacts.holds (h.heightSetup hs c hf), t, ?_⟩
  intro f hr hb w
  exact ⟨ok w f hr (.inr hb),
    h.selfTransform hs c hf w (ok 0 f hr (.inr hb)),
    fun x => ⟨f.mean_integrable _ x, f.mean_apply _ x⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
