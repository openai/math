module

public import OAI.NumberTheory.Langlands.Jensen.Graphed
import OAI.NumberTheory.Langlands.Jensen.PrimitiveClosure
import OAI.NumberTheory.Langlands.TestEmbedding

/-!
# Sampling interface closure
-/

namespace OAI.NumberTheory.Langlands.Jensen

private theorem graphedProof : GraphedAPI where
  preserve i _ _ hc ho h ht := by
    have := primitiveWorks.{0,0}
    apply h.of_embedding ho (fun hx => ht hx) hc i
    rintro _ _ ⟨_, _, hx, j, k⟩
    exact ⟨_, _, hx, j, fun z hz => (k z hz).symm⟩

public theorem GraphedAPI.proved : GraphedAPI := by
  exact graphedProof

end OAI.NumberTheory.Langlands.Jensen
