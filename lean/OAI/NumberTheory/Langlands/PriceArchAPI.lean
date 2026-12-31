module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BandRate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Energy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Overlap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.RectangularProfile
public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.IsCorrInput.CorrInputDefs
public import OAI.Analysis.Langlands.TimeCorr
public import OAI.NumberTheory.Langlands.ExplicitArchDefs
public import Mathlib.Algebra.BigOperators.Expect

import OAI.NumberTheory.Langlands.IsCorrInput.CorrWeight
import OAI.NumberTheory.Langlands.CorrStep

/-!
# Archimedean price formula (statement)

For a profile, the energy intercept plus local contact corrections = a
diagonal price minus the average chord (archimedean off-diagonal term).
When K is totally real the chord adjusts the diagonal itself.
We normalize chord and diagonal here with a factor 2 over the price.

Formula in particular for step profiles. Also: full band-intercept formula
and quadraticity. `ArchPriceTheory` packages the results.
-/

@[expose] public noncomputable section

open NumberField Multiplicative
open scoped BigOperators NNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Analysis.Langlands

/-- Archimedean chord, already on signals multiplied by `exp(x/2)`. -/
def archChord (F H : ℝ → ℂ) : ℝ :=
  (archDist 0 (timeCorr F H) - archDist 1 (timeCorr F H)).re

variable (K : Type) [Field K] [NumberField K]

/-- Archimedean diagonal term including log root discriminant. -/
def archDiag (F : ℝ → ℂ) : ℝ :=
  Real.log (rootDiscr K) * (timeCorr F F 0).re -
    (archDist 0 (timeCorr F F) + archDist 1 (timeCorr F F)).re

variable [IsGalois ℚ K]
local notation "G" => Gal(K/ℚ)

variable {K} in
def track (f : Profile G) (g : G) (x : ℝ) : ℂ := f.signal (ofAdd x, g)

variable {K} in
/-- Lipschitz-in-L¹ tracks. -/
def TrackGood (f : Profile G) : Prop := ∀ g, IsCorrInput (track f g)

/-- Compensated price intercept: half the average residual diagonal. -/
def archCost (c : G) (f : Profile G) : ℝ :=
  (𝔼 g : G, (archDiag K (track f g) -
    𝔼 σ : G, archChord (track f g) (track f (g * (σ * c * σ⁻¹))))) / 2

/-- Archimedean price formula and applications. -/
structure ArchPrice : Prop where
  finite {f : Profile G} (hf : TrackGood f) : energy K f.signal ≠ ⊤

  arch {φ : K →+* ℂ} {c : G} (hc : ComplexEmbedding.IsConj φ c)
    {f : Profile G} (hf : TrackGood f) :
    intercept K f + (∑' v : FinPlace K, (Place.finite v).weight * overlap v f f) / 2 =
      archCost K c f

  quadratic {ι : Type} [Fintype ι] (f : ι → Profile G) (hf : ∀ i, TrackGood (f i)) :
    ∃ Q : ι → ι → ℝ, (∀ i j, Q i j = Q j i) ∧ ∀ a : ι → ℝ≥0,
      intercept K (∑ i, a i • f i) = ∑ i, ∑ j, (a i : ℝ) * a j * Q i j

  band (x ℓ t : ℝ) (g : G) (hp : 0 < ℓ) (hs : ℓ ≤ Real.log 2) (ht : 0 ≤ t) :
    intercept K (Profile.colored x (x + ℓ) {g} t) =
      (Profile.colored x (x + ℓ) {g} t).moment * t * bandRate K ℓ

/-- Archimedean price theorem. Uses the mode-by-mode Artin comparison
and an explicit computation on the interval correlation. -/
class ArchPriceTheory : Prop where
  formula (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    IsSpectrum (ramPrimes K) (frobLaw K) → ArchPrice K

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open OAI.Analysis.Langlands OAI.NumberTheory.Langlands ArithmeticIntersections.Price

/-- Apply to step profiles. -/
lemma OAI.NumberTheory.Langlands.Profile.Step.trackGood {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {f : Profile Gal(K/ℚ)} (h : f.Step) : TrackGood f := by
  intro g
  have hc : HasCompactSupport (fun x => f (ofAdd x, g)) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (f.hasCompactSupport.image (show Continuous
        (fun z : TimeGroup Gal(K/ℚ) => z.1.toAdd) from continuous_fst))
    exact fun x hx => ⟨(ofAdd x, g), subset_closure hx, rfl⟩
  have hg := (IsCorrInput.of_step hc (h.section_step g)).exp_weight (1 / 2)
  exact hg.lipschitz_comp Complex.isometry_ofReal.lipschitzWith Complex.ofReal_zero
