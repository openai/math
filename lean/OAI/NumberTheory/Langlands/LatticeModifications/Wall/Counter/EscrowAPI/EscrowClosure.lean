module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Escrow
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Positive

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

public theorem EscrowAPI.proved [Test.TariffProof.Supply] : EscrowAPI where
  escrow q _ hz n r := by
    obtain ⟨σ,i,s,f,d,u,hu,rfl⟩ := Test.TariffProof.Supply.stencil hz
    exact escrow_of_stencil q f d hu n r

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
