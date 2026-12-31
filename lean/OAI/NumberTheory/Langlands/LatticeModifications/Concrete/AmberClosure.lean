module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Synthesis
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WeightConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.IssueClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CenterClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberWide
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Delivery
import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WarmClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PalmClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MintingClosure
import OAI.NumberTheory.Langlands.AG.Concrete.FloorClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.HomeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crown
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PairInvariantClosure

/-!
# Amber on Concrete
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open AG Space Wall
open scoped AG.Concrete

theorem amberFurniture (R : Roster) :
    Good (pt R.k) ∧ ReelBase R ∧ MarkActionLaws R.p R.k R.n R.E := by
  exact ⟨goodPtConcrete R.k,inferInstance,rationalInvariance ..⟩

theorem amberAPI (R : Roster) [R.Valid]
    [Good (pt R.k)] [ReelBase R] [MarkActionLaws R.p R.k R.n R.E] :
    AmberAPI R := by
  exact (amberPad R fun S => ⟨inferInstance,crownAPI S,inferInstance⟩).api

attribute [scoped instance 100] amberAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
