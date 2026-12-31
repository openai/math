module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Defs
public import OAI.NumberTheory.Langlands.HilbRep.HarmonicAverage
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
public import OAI.NumberTheory.Langlands.Schatten.Basic

/-!
# Wave trace formula on cylindrical tests

Interface for the conclusion of Theorem 48.2.1 (`alltests`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open _root_.MeasureTheory TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Pole term for a general test. -/
def poleIntegral (b : TimeGroup K → ℂ) : ℂ :=
  ∫ z : TimeGroup K, (Complex.exp (z.1.toAdd / 2) + Complex.exp (-z.1.toAdd / 2)) * b z ∂kappa K

/-- Trace class averages and the trace formula, also for open subgroups. -/
class AllTests [Wave K] (V : HilbRep (TimeGroup K)) : Prop where
  traceClass {b : TimeGroup K → ℂ} : CylTest b → Schatten.IsTraceClass (V.timeAverage b)
  identity {b : TimeGroup K → ℂ} : CylTest b →
    L K b = poleIntegral b - Schatten.trace (V.timeAverage b)
  traceClass_sub (H : OpenSubgroup K) {b : TimeGroup H → ℂ} : CylTest b →
    Schatten.IsTraceClass (V.subAverage H b)
  identity_sub (H : OpenSubgroup K) {b : TimeGroup H → ℂ} : CylTest b →
    Lsub H b = poleIntegral b - Schatten.trace (V.subAverage H b)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
