module

public import OAI.NumberTheory.Langlands.LatticeModifications.PackFeeAPI.PackFee
public import OAI.NumberTheory.Langlands.LatticeModifications.Paying
import OAI.NumberTheory.Langlands.LatticeModifications.PackFeeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Cable.BackBill
import OAI.NumberTheory.Langlands.LatticeModifications.FringeClosure

/-! # Pack and back fees -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

theorem packFeeAPI {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    [PerfectRing k p] [IsAlgClosed k] : PackFeeAPI p k := by
  exact _root_.OAI.NumberTheory.Langlands.LatticeModifications.packFeeAPI

theorem backAPI {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    [PerfectRing k p] [IsAlgClosed k] : Cable.BackAPI p k := by
  exact Cable.backAPI

attribute [scoped instance] packFeeAPI backAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
