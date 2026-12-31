module

public import OAI.NumberTheory.Langlands.HeckeChar.HeckeLine
public import OAI.NumberTheory.Langlands.HeckeChar.OpenStrip
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import OAI.NumberTheory.Langlands.HeckeLFunctions.Zeta
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.SpectralPackage
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.HeckeChar.GlobalUnitary

/-!
# Hecke character GRH via tower spectral package
-/

public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Langlands Langlands.FundamentalCurve

open Langlands.HeckeChar
open scoped Langlands.ED.Standard

variable {F : Type} [Field F] [NumberField F]

theorem hecke_analytic (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    ∃ m, χ.euler.AnalyticLaw (EulerData.signedSpectrum m χ.pure) := by
  let := HaveHarmonic.proved
  let := HaveTower.proved
  obtain ⟨B, hB⟩ := HaveBase.valid
  obtain ⟨T, hT⟩ := HaveTower.valid B
  have h := (T.spectralPackage.field (ClosureHom.of (algebraMap ℚ F))).hecke χ hχ
  exact ⟨_,h.toAnalyticLaw⟩

theorem heckeGRH_and_OpenStrip (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    χ.euler.GRH ∧ χ.OpenStrip := by
  obtain ⟨_,h⟩ := hecke_analytic χ hχ
  exact ⟨h.grh, OpenStrip.of_analyticLaw hχ h⟩

theorem riemannHypothesis_spectral : RiemannHypothesis := by
  exact riemannHypothesis_of_grh (heckeGRH_and_OpenStrip _ (isUnitary_of_isOfFinOrder _ .one)).1

end OAI.NumberTheory.Langlands.HeckeLFunctions
