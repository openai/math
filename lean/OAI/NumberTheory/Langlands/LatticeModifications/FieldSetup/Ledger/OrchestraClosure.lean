module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.OrchestraAPI
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.OrchestraProof
import OAI.NumberTheory.Langlands.LatticeModifications.RepClosed
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.PlaceTowerComp

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

theorem orchestraAPI : OrchestraAPI := by
  exact @orchestra_via_rep
    haveRep
    haveBridge
    haveTrajectory
    (Classical.ofNonempty)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
