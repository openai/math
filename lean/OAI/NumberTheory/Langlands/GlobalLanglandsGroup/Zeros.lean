module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TemperAPI
public import OAI.NumberTheory.Langlands.EulerData.RegularizationAPI
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra
public import OAI.NumberTheory.Langlands.LFuncBasic
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Coeff

/-!
# Grand Riemann hypothesis, spectral form

We formulate a result uniform in the choice of spectrum satisfying the trace
property. Existence is included. Thus, in particular, multiplicities are given
by the curve cohomology, on specializing to the spectrum from P3.
The standard results are the case with second input the trivial representation.
-/

@[expose] public section
noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]

namespace Isobar

/-- Rankin–Selberg pair data. -/
def pair (I J : Isobar F) : EulerData F :=
  (I.map (fun p => (J.map (fun q => p.cusp.pair q.cusp)).prod)).prod

/-- Rankin–Selberg pair root number. -/
def pairRootNumber (I J : Isobar F) : ℂˣ :=
  (I.map (fun p => (J.map (fun q => p.cusp.pairRootNumber q.cusp)).prod)).prod

end Isobar

def linearFactor (a : ℂ) : MerUnits :=
  MerUnits.ofEntire (· - a) (fun _ => analyticAt_id.sub analyticAt_const)
    ⟨1 + a, by simp⟩

def clearing (b : ℝ → ℕ) : MerUnits :=
  ∏ᶠ t : ℝ, (linearFactor (-Complex.I * t) * linearFactor (1 - Complex.I * t)) ^ b t

open Classical in
def trivialZeros (D : EulerData F) (s : ℂ) : ℕ :=
  D.shifts.countP (fun μ => ∃ j : ℕ, s = -μ - 2 * j)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] {ι : ClosureHom ℚ F}

/-- RH and determinant laws for automorphic data `D` with root number `ε`
and coefficient representation `E` (dual of X in the manuscript). -/
structure ZeLaw (D : EulerData F) (ε : ℂˣ) (E : URep.Class (ZF K ι)) : Prop where
  euler : D = E.euler
  exists_spectrum : ∃ m, E.euler.HasSpectrum m E.timeMult
  continuation : D.HasContinuation
  fe : D.HasFE ε
  tempered : D.Tempered
  shifts_card : D.shifts.card = Module.finrank ℚ F * E.dim
  rh (s : ℂ) (h : 0 < D.completedCentered.ord s) : s.re = 1/2
  divisor (m) (hm : E.euler.HasSpectrum m E.timeMult) :
    D.completedCentered.ord = EulerData.signedSpectrum m E.timeMult
  cleared : (clearing E.timeMult * D.completedCentered).EntireOrderOne
  finite (s : ℂ) : D.L.ord s = D.completedCentered.ord s + trivialZeros D s
  regularization (m) (hm : E.euler.HasSpectrum m E.timeMult) :
    D.DeterminantEtaLaw m E.timeMult

/-- Add simplicity of poles for individual cusp pairs. -/
structure CuspZeLaw (D : EulerData F) (ε : ℂˣ) (E : URep.Class (ZF K ι)) : Prop
    extends ZeLaw D ε E where
  simple (s : ℂ) : -1 ≤ D.completedCentered.ord s

variable (K ι) [HasCoeff K]

/-- Grand Riemann hypothesis and associated results. -/
structure Ze : Prop where
  cusp {n m : ℕ} [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m) :
    CuspZeLaw (π.pair τ) (π.pairRootNumber τ) (coeff K ι π * coeff K ι τ)
  isobar (I J : Isobar F) :
    ZeLaw (I.pair J) (I.pairRootNumber J) (I.coeff K ι * J.coeff K ι)
  product (I J : Isobar F) :
    (I.pair J).completedCentered =
      (I.map (fun p => (J.map (fun q => (p.cusp.pair q.cusp).completedCentered)).prod)).prod
