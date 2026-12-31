module

public import OAI.NumberTheory.Langlands.Divisor
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.Param.EulerOps
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# P3 coefficient theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open FundamentalCurve Wave EulerData
open scoped ContDiff

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [FullLocal K]
    (H : Harmonic K)
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

/-- The analytic laws in manuscript conventions. `signedSpectrum m b` has contributions
at `1/2+it` with `m t`, and negative contributions at `-it`, `1-it` with `b t`. -/
structure AnalyticReport (E : URep.Class (ZF K ι)) (m : ℝ → ℕ) : Prop where
  tempered : E.euler.Tempered
  spectral : E.euler.HasSpectrum m E.timeMult
  analytic : E.euler.AnalyticLaw (signedSpectrum m E.timeMult)
  determinantEta : E.euler.DeterminantEtaLaw m E.timeMult
  dual : E.dual.euler = E.euler.bar
  reflection (ε) : E.euler.HasFE ε → ∀ s,
    E.euler.completedCentered s = ε * E.dual.euler.completedCentered (1-s)

variable (A : HilbRep (ZF K ι)) [FiniteDimensional ℂ A] (hA : A.Unitary)

/-- P3 spectral laws for any unitary coefficient, here `A` (i.e. X∨).
`middle` counts exponents in the degree-one flow, or equivalently multiplicities
of normalized intertwiners from X to time twists of H (`lineMultiplicity`). -/
structure Report : Prop where
  flow d : (H.flow d (KF K ι) A).FlowLaw (Harmonic.weight d)
  finite d s : FiniteDimensional ℂ ((H.flow d (KF K ι) A).exponent s)
  even_dim d (hd : d ≠ 1) (t) :
    (H.flow d (KF K ι) A).lineDim (Harmonic.weight d) t =
      (A.parameter hA).timeMult (-t)
  divisor : H.divisor (KF K ι) A =
    signedSpectrum (H.middle (KF K ι) A) (A.parameter hA).timeMult
  trace (h : ℝ → ℂ) : ContDiff ℝ ∞ h → HasCompactSupport h →
    H.supertrace (KF K ι) A h = (A.parameter hA).euler.trace h
  analytic : AnalyticReport (A.parameter hA) (H.middle (KF K ι) A)

variable [EulerBounds K] [ParamFamily.EulerTheory]
    (ha : SpectralAnalyticTheorem) (he : DeterminantEtaTheorem)

include ha he

theorem analyticReport {E : URep.Class (ZF K ι)} {m}
    (hs : E.euler.HasSpectrum m E.timeMult) : AnalyticReport E m := by
  have ht := EulerBounds.tempered E
  have an := ha ht hs
  have hd : E.dual.euler = E.euler.bar := by
    rw [URep.Class.euler, URep.Class.toParam_dual, Param.fullEuler_dual _ E.unitary_toParam]
  refine ⟨ht, hs, an, he ht hs, hd, ?_⟩
  intro ε hε s
  rw [hd, an.continuation.completedCentered_bar, MerUnits.conjugate_apply,
    map_sub, map_one]
  exact hε.eqn_centered _

theorem report [MeasurableSpace K] [Wave K] [MassLaws H]
    [CharacterLaw K] [FlowLaws H] : Report H A hA where
  flow d := FlowLaws.law d (KF K ι) A hA
  finite d s := H.finite_exponent _ A hA d s
  even_dim := H.even_dim _ A hA
  divisor := H.divisor_eq _ A hA
  trace := H.trace_formula A hA
  analytic := analyticReport ha he (H.spectrum A hA)

end OAI.NumberTheory.Langlands.HeckeLFunctions
