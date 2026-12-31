module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact.Wave
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.ExtensionAPI
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Conclusion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Absolute
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.ArchMass
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Extension
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Criteria

/-!
# Unnormalize extension formulas
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

open CompactlySupported

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [Wave K] {H : Harmonic K}

private def pole (z : TimeGroup K) :=
  Complex.exp (z.1.toAdd / 2) + Complex.exp (-z.1.toAdd / 2)

private abbrev avg (H : Harmonic K) := H.toHilbRep.timeAverage
private abbrev Ext (H : Harmonic K) :=
  Extension H.toHilbRep (avg H) (weightedGauge K) pole

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] [Wave K] in
private theorem gTC {b} (hb : b ∈ nuclearGraphs H) :
    IsTraceClass (avg H (weighted b)) := by
  unfold avg
  rw [← graphOp_weighted]
  exact hb

private theorem paid' (m : Reg.ArchMass K) (h : Ext H) :
    Paid H where
  ae {b} hb := ((h.admits (test_cc (weighted b)) (gTC hb)).ae).mono
    fun _ hx => Regular.ok m b.continuous b.hasCompactSupport hx
  int hb := (h.admits (test_cc _) (gTC hb)).int
  trace {b} hb := by
    rw [H.graphSTr_eq, graphOp_weighted, ← poleIntegral_weighted]
    exact (h.formula (test_cc _) (gTC hb)).symm

private theorem bound (h : Ext H) (p : Price H (weightedGauge K)) (q : Paid H) (T) :
    ∃ c : ℝ≥0, ∀ b : nuclearGraphs H, Box T b.val →
      ‖q.collapse b‖ₑ ≤ c * weightedGauge K b.val := by
  obtain ⟨C,g⟩ := h.bound T
  obtain ⟨D,u⟩ := p.twist.1 T
  refine ⟨C*D, fun b hb => ?_⟩
  have hb' : Box T (weighted b.val) :=
    fun z hz => by rw [weighted_apply, hb z hz, smul_zero]
  rw [Lp.enorm_def, eLpNorm_congr_ae (q.collapse_ae b), eLpNorm_one_eq_lintegral_enorm
    ((Lp.aestronglyMeasurable (q.collapse b)).congr (q.collapse_ae b)), ENNReal.coe_mul, mul_assoc]
  exact (g _ (test_cc _) hb').trans (mul_le_mul_right (u _ (test_cc _) hb) _)

public theorem conclusion_of [WaveContact K] [Wave.AllTests H.toHilbRep] [Reg.Absolute K]
    (w : Wave.Basic (Wave.L K) (Wave.omega K)) (m : Reg.ArchMass K)
    (c : Criterion H.toHilbRep H.toHilbRep.timeAverage (weightedGauge K))
    (d : DiagonalBound (weightedGauge K))
    (f : FourierLaw K) :
    Conclusion H := by
  have a : Average H.toHilbRep (avg H) :=
    ⟨H.unitary, fun h => H.toHilbRep.timeAverage_apply h.cont h.supp, Wave.AllTests.traceClass⟩
  have h : Ext H := extension m a c w.finite d (by unfold pole; fun_prop) fun _ hf =>
    (Reg.Absolute.wave hf).symm.trans (Wave.AllTests.identity (V := H.toHilbRep) hf)
  let p : Price H (weightedGauge K) := ⟨a,c⟩
  exact ⟨f,p,paid' m h, bound h p (paid' m h)⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
