module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HeightConclusion.TowerConclusion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Coherence
public import OAI.NumberTheory.Langlands.PostIso
public import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts.HeightFactsProof

/-!
# Packaging height conclusion
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ED ArithmeticIntersections Arith WireSys Level

public theorem HeightSetup.conclusion
    [Division] [Division.Laws] [PencilExtension.{0}]
    [Resolutions] [BasedLifts] [BasedUniqueAPI] [BasedTestAPI] [HeightAPI]
    {B : Base} [B.R.NeutralTensor] {T : Tower B} (h : T.HeightSetup) :
    T.HeightConclusion := by
  let := (h.setup full true).coherent
  have hs := (h.setup full true).scalar
  have valid (L : T.Level) := L.D.sub.horiz_valid true (h.setup L true).form
  refine ⟨h.coherentHeight, fun q => HeightFacts.holds (h.setup _ _), ?_, ?_, ?_⟩
  · intro L M hle
    exact Sub.exists_inclusion (h.quotient hle).sub_le (le_refl _) (valid L) (valid M)
  · intro L M i hi d _ A ha
    exact ⟨(Sub.based_similarity hs i).horiz ha, hi.hvec hs (valid L) (valid M) ha⟩
  · apply (h.dense_lie_unary full true fun _ => le_rfl).mono
    rintro _ ⟨q, _, ha⟩
    exact ⟨q, ha⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
