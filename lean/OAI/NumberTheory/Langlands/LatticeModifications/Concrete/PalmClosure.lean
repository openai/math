module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelBaseClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelConcrete
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Legible
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelFace
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTurn
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LegibleProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FaceProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTurnProof
import OAI.NumberTheory.Langlands.LatticeModifications.Locket.CameoProof
import OAI.NumberTheory.Langlands.LatticeModifications.CourierProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.EAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SageTurnProof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.ClosureWrap
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LegendClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.AG.Net.StackClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesCrossClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureExcision

/-!
# Concrete reel closure: transport of charge

-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Set _root_.CategoryTheory AG Space

open Wall
open scoped AG.Concrete

attribute [local instance]
  Mint.eAPI wrapAPI Net.stackClosure

variable (R : Roster)

scoped instance : ReelLegible R := by
  have := chowField R.k R.p
  have := uBranch.Transfer.courier (k := R.k) R.p R.n R.E
  exact reelLegible R (fun S => (tidy S).zar)

scoped instance : ReelFace R := by
  have := chowField R.k R.p
  have := Locket.cameoLaw R.p R.k R.n R.E
  exact reelFace R (fun S => (tidy S).zar)

scoped instance : ReelTurn R := by
  have := chowField R.k R.p
  have := uBranch.Transfer.courier (k := R.k) R.p R.n R.E
  have := sageRotor R
  exact reelTurn R (fun S => (tidy S).zar)

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
