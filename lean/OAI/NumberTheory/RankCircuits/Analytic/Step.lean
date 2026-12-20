module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Harvest
public import OAI.NumberTheory.RankCircuits.Analytic.Local
public import OAI.NumberTheory.RankCircuits.Analytic.Calibration
public import OAI.NumberTheory.RankCircuits.WAPI
import OAI.NumberTheory.RankCircuits.Analytic.DES.Response
import OAI.NumberTheory.RankCircuits.Analytic.Gaussian
import OAI.NumberTheory.RankCircuits.Place.Split

public section

namespace OAI.NumberTheory.RankCircuits.Analytic

open DeskTheory

theorem analyticStep [Spectrum.WAPI] :
    ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
      (S : Scene) (P : Setup F S),
      Laws P → Harvest P → Rebates P → Gaussian P ∧ Destruction P := by
  intro F _ _ _ S P laws harvest rebates
  obtain ⟨p, _, v, ρ, h⟩ := pad_exists_split F 0
  exact ⟨GScan.gaussian_of_place P ⟨p,v⟩ ρ h, DES.destruction P⟩

end OAI.NumberTheory.RankCircuits.Analytic
