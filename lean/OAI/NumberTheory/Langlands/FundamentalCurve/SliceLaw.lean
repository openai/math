module

public import OAI.NumberTheory.Langlands.ContactSlice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Defs
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
public import OAI.NumberTheory.Langlands.Explicit.SpectralDefs
public import OAI.NumberTheory.Langlands.ExplicitRational

/-! Prime slice contact law (P2, especially Picard). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open TimeGroup _root_.MeasureTheory

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Field coefficients from normalized contact slices. -/
def sliceCoeff {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (P : ∀ v : FinPlace F, Prolong K ι v) (f : ZF K ι → ℂ)
    (r : FinPlace F × ℕ+) : ℂ :=
  ∫ z, f z.1 ∂((P r.1).primeSlice r.2)

variable (K)

/-- Positive contact slices normalized by log-norm are probabilities. -/
class SliceNorm : Prop where
  prob {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {v : FinPlace F}
    (P : Prolong K ι v) (j : ℕ+) : IsProbabilityMeasure (P.primeSlice j)

attribute [instance] SliceNorm.prob

/-- Positive-time prime coefficients for any bounded smooth central multiplier. -/
class SliceLaw [Wave K] : Prop where
  coeff {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (P : ∀ v : FinPlace F, Prolong K ι v)
    {f : ZF K ι → ℂ} :
    CylSmooth f → (∃ C, ∀ z, ‖f z‖ ≤ C) → (∀ a z, f (a * z * a⁻¹) = f z) →
    Explicit.HasPrimeCoeffs (fun h => Wave.Lsub (KF K ι) (fun z => h z.1.toAdd * f z))
      (rationalCoeffs (sliceCoeff P f))

variable {K} [SliceNorm K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  (P : ∀ v : FinPlace F, Prolong K ι v) {f : ZF K ι → ℂ}

theorem norm_sliceCoeff_le {C : ℝ} (h : ∀ z, ‖f z‖ ≤ C)
    (r : FinPlace F × ℕ+) : ‖sliceCoeff P f r‖ ≤ C := by
  simpa [sliceCoeff] using (norm_integral_le_of_norm_le_const (μ := (P r.1).primeSlice r.2)
    (f := fun z => f z.1) (Filter.Eventually.of_forall (fun z => h z.1)))

theorem bddCoeffs_sliceCoeff (h : ∃ C, ∀ z, ‖f z‖ ≤ C) :
    Explicit.BddCoeffs (rationalCoeffs (sliceCoeff P f)) := by
  obtain ⟨C, hc⟩ := h
  exact ⟨_, fun m => norm_rationalCoeffs_le m ((norm_nonneg _).trans (hc 1))
    (fun r _ => norm_sliceCoeff_le P hc r)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
