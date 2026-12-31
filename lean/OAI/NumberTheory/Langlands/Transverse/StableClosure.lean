module

public import OAI.NumberTheory.Langlands.Transverse.StableScope
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
import OAI.NumberTheory.Langlands.Transverse.StableProof
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseClosure

/-!
# Closure: Stable splitting
-/

public section

namespace OAI.NumberTheory.Langlands.Transverse

theorem base_stable (B : Base) [B.Valid] [B.R.NeutralTensor] :
    StableScope (len B.R.N) := by
  exact (BaseStrongAPI.proved.strong B).stableScope (BaseTailsAPI.proved.tails B)

end OAI.NumberTheory.Langlands.Transverse
