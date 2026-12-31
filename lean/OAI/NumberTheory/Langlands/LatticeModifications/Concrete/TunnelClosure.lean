module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Tunnel
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.TunnelProof
import OAI.NumberTheory.Langlands.AG.GD.WeakRestrict

/-! # Closure: Tunnel -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall Counter

@[scoped instance 100]
theorem tunnelAPI (G : Ground) : TunnelAPI G := by
  exact tunnelAPI_of G fun _ _ _ h => (AG.GD.weak_restrict_iff h).mp

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
