module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.AllTests
public import OAI.NumberTheory.Langlands.FiniteOffOne

/-!
# Off-identity trace formula
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.MeasureTheory TimeGroup Filter Topology

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]

/-- Trace formula for tests vanishing near 1, including trace class
for all tests. -/
structure OffIdentity (V : HilbRep (TimeGroup K)) (μ : Measure (TimeGroup K)) : Prop where
  finite : FiniteOffOne μ
  traceClass {b : TimeGroup K → ℂ} : CylTest b → Schatten.IsTraceClass (V.timeAverage b)
  identity {b : TimeGroup K → ℂ} : CylTest b → b =ᶠ[𝓝 1] 0 →
    Wave.poleIntegral b - Schatten.trace (V.timeAverage b) = ∫ z, b z ∂μ

end OAI.NumberTheory.Langlands.FundamentalCurve
