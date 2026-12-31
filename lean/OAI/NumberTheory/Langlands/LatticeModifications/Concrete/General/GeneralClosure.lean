module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Empty
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedIntegral
public import OAI.NumberTheory.Langlands.LatticeModifications.Landmark
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkerSweepLaw.Sweep
public import OAI.NumberTheory.Langlands.LatticeModifications.TransferPD
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Finery
public import OAI.NumberTheory.Langlands.LatticeModifications.DropHomotopy
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.LatticeModifications.LandmarkLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Savanna.Topography
import OAI.NumberTheory.Langlands.LatticeModifications.Polish
import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Swivel
import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Rise
import OAI.NumberTheory.Langlands.LatticeModifications.Pristine
import OAI.NumberTheory.Langlands.LatticeModifications.PristinePD
import OAI.NumberTheory.Langlands.LatticeModifications.TransferWalk
import OAI.NumberTheory.Langlands.LatticeModifications.Railway.SweepProof
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedBurst
import OAI.NumberTheory.Langlands.LatticeModifications.DropProof
import OAI.NumberTheory.Langlands.TeichHomotopy
import OAI.NumberTheory.Langlands.LatticeModifications.SingleTopProof
import OAI.NumberTheory.Langlands.AG.Concrete.LocalDegreeClosure
import OAI.NumberTheory.Langlands.AG.Concrete.DescentClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureLang
import OAI.NumberTheory.Langlands.AG.EtaleSource
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Dome
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleBasis

/-! Marker calibration closure. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete.General
open AG
open scoped AG.Concrete

variable (G : Wall.Savanna)
    (n : ℕ) (E : Type) [Finite E]

open _root_.CategoryTheory

attribute [local instance] etaleSourceAPI

private theorem openSurj : OpenSurjAPI G.k :=
  by
    have := chowField G.k G.p
    exact Wall.openSurjAPI _

attribute [local instance] openSurj

private theorem pace : Rotary.Pace G.p G.k n E :=
  by
    have := chowField G.k G.p
    intro σ v
    have s : IsPullback (chain.F G.p G.k 1 σ v) (chain.src ..) (chain.src ..)
        (latSpace.F G.p G.k n 1 σ) := .of_horiz_isIso ⟨rfl⟩
    refine ⟨s, ?_⟩
    change ((_ : ℚ) • chain.orient ..).base s = chain.orient ..
    have pp : (G.p : ℚ) ^ wordDim v ≠ 0 := by
      have := (Fact.out : G.p.Prime).pos; positivity
    rw [← Op.baseₗ_apply, map_smul, Op.baseₗ_apply, ChainTempo.orient_F, neg_mul, one_mul,
      zpow_neg, zpow_natCast, smul_smul, mul_inv_cancel₀ pp, one_smul]

@[scoped instance]
theorem activateLandmarkLaw [Good (Space.pt G.k)] : LandmarkLaw G.p G.k n E := by
  have := chowField G.k G.p
  have := G.joltAPI n E G.contract
  exact uBranch.landmarkLaw ..

@[scoped instance]
theorem activateRiseLaw [MarkerAPI G.p G.k n E] : uBranch.RiseLaw G.p G.k n E := by
  exact Rotary.riseLaw ..

@[scoped instance]
theorem activateRefinery : uBranch.Refinery G.p G.k n E := by
  have := chowField G.k G.p
  exact uBranch.refinery ..

@[scoped instance]
theorem activatePristine : Pristine G.p G.k n E := by
  have := chowField G.k G.p
  exact Pristine.proof ..

@[scoped instance]
theorem activatePristinePD : PristinePD G.p G.k n E := by
  have := chowField G.k G.p
  have := G.joltAPI n E G.contract
  exact uBranch.Once.pristinePD ..

@[scoped instance]
theorem activateTransferLaw : TransferLaw G.p G.k n E := by
  have := chowField G.k G.p
  have := Rotary.swivel G.p G.k n E (pace G n E)
  exact uBranch.transferLaw ..

@[scoped instance]
theorem activateMarkerSweepLaw : MarkerSweepLaw G.p G.k n E := by
  have := chowField G.k G.p
  exact Railway.markerSweepLaw ..

@[scoped instance]
theorem activateDrop : DropHomotopy G.p G.k n E := by
  have := chowField G.k G.p
  exact dropHomotopy G.p G.k n E (G.teich_homotopy n E)

@[scoped instance]
theorem activateMarkerIntegralAPI : MarkerIntegralAPI G.p G.k n E := by
  have := chowField G.k G.p
  have := Rotary.swivel G.p G.k n E (pace G n E)
  have := singleTop G.p G.k n E
  have := dome G.p G.k n E
  have := J.allValid
  exact uBranch.markerIntegralAPI (pace G n E)

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete.General
