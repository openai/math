module

public import OAI.NumberTheory.Langlands.LatticeModifications.Paycheck
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.CubeBoard
import OAI.NumberTheory.Langlands.LatticeModifications.Paycheck.Tour.Close

namespace OAI.NumberTheory.Langlands.LatticeModifications.Paycheck

open Custodian

public theorem from_wages [Pillar.WageKit] [Mirror.BoardKit] [PIT.LumenKit] [LooseKit]
    [PrintingKit] : PaycheckKit := by
  constructor
  intro I s M p b punch d a a' g r D _ lt h fund
  exact h.toPledge_of_wins (fun t => t.wins lt fund (fun w => w.earned))

end OAI.NumberTheory.Langlands.LatticeModifications.Paycheck
