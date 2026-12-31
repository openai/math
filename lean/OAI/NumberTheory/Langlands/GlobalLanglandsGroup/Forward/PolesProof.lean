module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GeoPole
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra
public import OAI.NumberTheory.Langlands.EulerData.AnalyticAPI
public import OAI.NumberTheory.Langlands.LocalBasic
import OAI.NumberTheory.Langlands.Good
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.URep.Class.GlobalLanglandsGroupTimeMult

/-! The pole input from P3. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open HeckeLFunctions

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
  [Stabilizers K] [PrimeDistribution K] [FullLocal K] [FullLocalBasic K]
  [HasSpectra K] [EulerBounds K]

theorem geoPole (h : EulerData.SpectralAnalyticTheorem) : GeoPole K ι := by
  choose m hm using fun (X : URep.Class (ZF K ι)) ↦ HasSpectra.spectrum X
  have L (X) := h (EulerBounds.tempered X) (hm X)
  refine ⟨fun X ↦ ?_, EulerBounds.tempered, fun X ↦ (L X).continuation,
    fun X ↦ (L X).fe, fun X ↦ ?_⟩
  · let P := X.toParam
    filter_upwards [P.eventually_goodAt] with v hv f hf
    rw [P.fullEuler_roots, ((P.unramified_locFin _).mpr hv).eulerRoots_frob,
      ← hv.roots_inv_eq_locFin _ hf]
    simp [P]
  · rw [(L X).ord]
    norm_num [EulerData.signedSpectrum, URep.Class.timeMult_at_zero]

theorem poles (h : EulerData.SpectralAnalyticTheorem) : Poles K ι :=
  (geoPole K ι h).forward

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
