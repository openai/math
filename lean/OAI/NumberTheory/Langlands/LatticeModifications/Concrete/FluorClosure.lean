module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FluorLaw.FluorAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FluorProof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TearClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LegendClosure

/-! Fluor law at the concrete geometry data. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall AG
open scoped AG.Concrete

theorem fluorLaw (R : Roster) [ReelBase R] : FluorLaw R := by
  exact Wall.fluorLaw R

attribute [scoped instance] fluorLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
