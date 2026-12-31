module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Empty
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedIntegral
public import OAI.NumberTheory.Langlands.LatticeModifications.Landmark
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkerSweepLaw.Sweep
public import OAI.NumberTheory.Langlands.LatticeModifications.TransferPD
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Finery
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.General.GeneralClosure

/-! Marker calibration closure. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG
open scoped AG.Concrete

variable (G : Wall.Ground)
    (n : ℕ) (E : Type) [Finite E]

@[scoped instance]
theorem activateLandmarkLaw [Good (Space.pt G.k)] : LandmarkLaw G.p G.k n E := by
  exact General.activateLandmarkLaw G.savanna n E

@[scoped instance]
theorem activateRiseLaw [MarkerAPI G.p G.k n E] : uBranch.RiseLaw G.p G.k n E := by
  exact General.activateRiseLaw G.savanna n E

@[scoped instance]
theorem activateRefinery : uBranch.Refinery G.p G.k n E := by
  exact General.activateRefinery G.savanna n E

@[scoped instance]
theorem activatePristine : Pristine G.p G.k n E := by
  exact General.activatePristine G.savanna n E

@[scoped instance]
theorem activatePristinePD : PristinePD G.p G.k n E := by
  exact General.activatePristinePD G.savanna n E

@[scoped instance]
theorem activateTransferLaw : TransferLaw G.p G.k n E := by
  exact General.activateTransferLaw G.savanna n E

@[scoped instance]
theorem activateMarkerSweepLaw : MarkerSweepLaw G.p G.k n E := by
  exact General.activateMarkerSweepLaw G.savanna n E

@[scoped instance]
theorem activateMarkerIntegralAPI : MarkerIntegralAPI G.p G.k n E := by
  exact General.activateMarkerIntegralAPI G.savanna n E

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
