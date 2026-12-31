module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelBaseClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelConcrete
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.TrayProof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.AG.ClosureWrap
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure

/-!
# Concrete reel closure: Tap, Trim
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Set _root_.CategoryTheory AG Space

open Wall
open scoped AG.Concrete

scoped instance (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
    [IsAlgClosed k] (n : ℕ) (E : Type) [Finite E] : TrayAPI p k n E := by
  have := chowField k p
  have := wrapAPI k
  have := ZeroCast.charP k p
  exact trayAPI p k n E

variable (R : Roster)

scoped instance : ReelTap R := by
  have := chowField R.k R.p
  exact (legend_tale R (fun S => (tidy S).zar)).1

scoped instance [BMLaws (Space R.k)] [CycleAPI R.k] : ReelTrim R := by
  exact (legend_tale R (fun S => (tidy S).zar)).2

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
