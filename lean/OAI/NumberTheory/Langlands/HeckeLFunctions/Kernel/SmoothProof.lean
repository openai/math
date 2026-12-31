module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Smooth
public import OAI.NumberTheory.Langlands.HeckeLFunctions.AllTests
public import OAI.NumberTheory.Langlands.Deduction

/-!
# Calibration from Wave identity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.MeasureTheory CompactlySupported TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

  [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.Wave K]

open FundamentalCurve

theorem localReg [PrimeDistribution K] [WaveContact K] [Wave.Tails K]
    (h : Reg.ArchMass K) : LocalReg K where
  prescription {E} _ _ _ _ _ {b} hb := by
    have ht : CylTest (normalize b) :=
      hb.smul_left (cylSmooth_of_time (f := fun t => Real.exp (t/2)) (by fun_prop))
    refine ⟨fun x => ?_, Reg.continuous_reg h ht, ht.reg_hasCompactSupport⟩
    exact Regular.ok h b.continuous b.hasCompactSupport (Reg.integrable_regSub h ht x)

theorem calibration (H : Harmonic K) [LocalReg K]
    [Reg.Absolute K] [Wave.AllTests H.toHilbRep] : Calibration H where
  smooth := graphOp_traceClass H _
  trace b hb := by
    rw [H.graphSTr_eq, ← graph_wave H b hb]
    exact Reg.Absolute.wave (weighted_cyl b hb)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
