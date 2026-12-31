module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Obtain
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.LatticeModifications.Obtain.ObtainProof
import OAI.NumberTheory.Langlands.LatticeModifications.Dome
import OAI.NumberTheory.Langlands.AG.Concrete.DescentClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureLang
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.General.GeneralClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SingleTopProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesClosure

/-! Concrete obtain closure. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG
open scoped AG.Concrete

theorem activateObtain (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E] : Obtain p k n E := by
  have := chowField k p
  let G : Wall.Savanna := { p, k }
  have : Pristine p k n E := General.activatePristine G n E
  have : PristinePD p k n E := General.activatePristinePD G n E
  have : DropHomotopy p k n E := General.activateDrop G n E
  have := dome p k n E
  have := singleTop p k n E
  have := J.allValid
  exact Obtain.proof

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
