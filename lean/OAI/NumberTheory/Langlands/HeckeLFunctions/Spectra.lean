module

public import OAI.NumberTheory.Langlands.LocalEuler
public import OAI.NumberTheory.Langlands.UDual.CompactCasimir
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
public import OAI.NumberTheory.Langlands.URep.Class.TimeGroupTimeMult
public import OAI.NumberTheory.Langlands.EulerData.Spectrum
public import OAI.NumberTheory.Langlands.EulerData.CountWeight

/-!
# Motion spectral outputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K]

/-- Spectra for all unitary parameters (including all number fields).
`E` corresponds to paper notation X∨ in the spectral formula of P3.
No geometric realization specified. -/
class HasSpectra : Prop where
  spectrum {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (E : URep.Class (ZF K ι)) : ∃ m, E.euler.HasSpectrum m E.timeMult

/-- Basic size properties, independent of spectral constructions. -/
class EulerBounds : Prop where
  tempered {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (E : URep.Class (ZF K ι)) : E.euler.Tempered
  shifts_card {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (E : URep.Class (ZF K ι)) : E.euler.shifts.card = Module.finrank ℚ F * E.dim
  countParams {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (E : URep.Class (ZF K ι)) : E.euler.CountParams E.timeMult

/-- Control at a fixed compact Lie level, also independent of spectral constructions. -/
class UniformLaw : Prop where
  bound {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G] (π : ZF K ι →ₜ* G) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : UDual G,
      Real.log (ρ.val.comp π).euler.conductor ≤ C * ρ.dim ∧
      ∀ μ ∈ (ρ.val.comp π).euler.shifts, ‖μ‖ ≤ C * (1 + Real.sqrt ρ.casimir)

end OAI.NumberTheory.Langlands.HeckeLFunctions
