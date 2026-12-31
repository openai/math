module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Report
public import OAI.NumberTheory.Langlands.HeckeChar.HeckeLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Places
public import OAI.NumberTheory.Langlands.UDual.FlowCasimir
public import OAI.NumberTheory.Langlands.CountFreq
import OAI.NumberTheory.Langlands.HeckeLFunctions.UniformMultiplicity

/-!
# Package for headline spectral results about one harmonic realization

Each law is developed independently to the extent possible.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Langlands

open Langlands.FundamentalCurve Langlands.GlobalLanglandsGroup Wave Langlands.EulerData

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [FullLocal K]
    [HasPicard K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [HasContact K] [Wave K] (H : Harmonic K)

/-- Results over each number field. -/
structure FieldReport {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) : Prop where
  /-- For every unitary coefficient, spectral trace, divisor of completion computed in
  terms of eigenspaces; growth, functional equation, determinant, eta laws. -/
  coefficient (A : HilbRep (ZF K ι)) [FiniteDimensional ℂ A] (hA : A.Unitary) : Report H A hA
  /-- Theorem on zeros for unitary Hecke characters (includes χ = 1). -/
  hecke (χ : HeckeChar F) (hχ : χ.IsUnitary) : χ.Law H.toHilbRep ι
  /-- The uniform multiplicity estimate. -/
  multiplicity {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
      (π : ZF K ι →ₜ* G) {κ : Type} [Fintype κ] (b : Module.Basis κ ℝ (LieAlg G)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : UDual G) (X : URep (ZF K ι)) (c : ℝ),
      X.cl = ρ.val.comp π → ρ.Eigen b c →
      ∀ (T : ℝ) (s : Finset ℝ), (∀ t ∈ s, |t - T| ≤ 1) →
      (∑ t ∈ s, (H.twistedMult (KF K ι) X t : ℝ)) ≤
        C * ρ.dim * Real.log (2 + c + |T|)
  /-- Paper 2 uniform conductor estimate. -/
  conductor (E : URep.Class (ZF K ι)) {M : ℝ}
      (hM : ∀ μ ∈ E.euler.shifts, ‖μ‖ ≤ M) (T : ℝ) :
    (freqSub (KF K ι) E.dual).real (Set.Icc (T-1) (T+1)) ≤ conductorConstant *
      (Real.log E.euler.conductor +
        Module.finrank ℚ F * E.dim * Real.log (2 + M + |T|))

/-- Papers 2/3 spectral results for one realization. Purely structural
results (e.g. duality) separately in `Harmonic`. -/
structure SpectralPackage : Prop where
  field {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) : FieldReport H ι
  character : CharacterLaw K
  place : PlaceLaw K
  flow : FlowLaws H
  masses : MassLaws H
  harmonic : HarmonicLaw H.toHilbRep
  hecke : HeckeChar.Comparisons K

theorem package [CharacterLaw K] [PlaceLaw K]
    [MassLaws H] [FlowLaws H] [FieldLaws K] [HarmonicLaw H.toHilbRep]
    [Picard K] [HeckeChar.Comparisons K] [EulerBounds K] [UniformLaw K]
    [ParamFamily.EulerTheory]
    (ha : SpectralAnalyticTheorem) (he : DeterminantEtaTheorem) :
    SpectralPackage H where
  field _ :=
    { coefficient A _ hA := report H A hA ha he
      hecke χ hχ := HeckeChar.law _ _ χ hχ ha
      multiplicity π _ _ b := uniform_multiplicity_basis _ π b
      conductor := conductor_bound }
  character := inferInstance
  place := inferInstance
  flow := inferInstance
  masses := inferInstance
  harmonic := inferInstance
  hecke := inferInstance

end OAI.NumberTheory.Langlands.HeckeLFunctions
