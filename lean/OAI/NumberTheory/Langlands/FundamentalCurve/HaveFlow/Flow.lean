module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveFlow
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.MassProof
import OAI.NumberTheory.Langlands.Harmonic.LawsProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.TraceAPIClosure

/-!
# Closure of generic flow laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Wave

theorem HaveFlow.proved : HaveFlow where
  mass {_} _ _ _ _ _ _ H _ := massLaws H
  flow {K} _ _ _ _ _ _ _ _ _ _ H _ := by
    let := massLaws H
    let := traceAPI
    exact H.flowLaws (Laws.spectral (K := K)).bound

end OAI.NumberTheory.Langlands.FundamentalCurve
