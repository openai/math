module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.BasicLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-!
# Entry isomorphisms for direct mode
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

theorem barePlus [DayPlusLaw] [Serre.Available.{0}] (K : Ac.{0}) [Tensor K] :
    (bareDepot K .direct).Plus where
  enter_iso gate a b := a.enter_iso b gate.le gate.slots gate.admits

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
