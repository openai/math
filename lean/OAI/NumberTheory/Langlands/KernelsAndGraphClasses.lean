module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Adapter
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HarmonicHeight
public import OAI.NumberTheory.Langlands.HeckeLFunctions.HaveHarmonic.HaveHarmonicClosure
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Cohomology
public import OAI.NumberTheory.Langlands.FundamentalCurve.FiniteReg
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.TraceAPIClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveTailsClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRegClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DivPull

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
open FundamentalCurve Forms CompactlySupported

variable {k : Type} [Field k] [Points k]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [Wave K] [FullLocal K]

/-- To read the kernel theorems on the geometry.
Bundles the inputs and results with the *same* `K`, ground, harmonic datum,
and comparison complex degree (`deg`, used even for the geometric Encore);
no transport between models needed.
`d₀ d` are the tower degrees in this formulation.
-/
structure Together (H : Harmonic K) (A : Album k (land K) H)
    (d₀ : C_c(PlacePt K, ℝ) →ₗ[ℝ] ℝ) (d : C_c(PlacePt K, ℂ) →ₗ[ℂ] ℂ) : Prop
    extends Summary H where
  degree : deg K = d
  encore : A.Encore d₀ (deg K)
  finiteOutside : FiniteOutside K

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open HeckeLFunctions Kernel Forms
open scoped ED.Standard Forms.Actual FCScalar

attribute [local instance] HaveHarmonic.proved HaveCompact.proved HaveLevelScores.proved

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]

theorem kernelTogether (o) :
    Together T.harmonic (T.choral.book o).album
      (Level.full (T := T)).divDeg (Level.full (T := T)).divDegC := by
  let := haveTails
  let := T.divPull
  let := Wave.traceAPI
  have : T.harmonic.NaturalKernel (Level.full (T := T)).ground (Level.full (T := T)).divDegC :=
    (T.choral.reprise o).natural
  refine ⟨Kernel.Tower.package T T.harmonic T.calibrated, Kernel.Tower.degree T, ?_,
    EnoughLocal.outside T⟩
  rw [Kernel.Tower.degree T]
  exact T.choral.reprise o

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
