module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain

/-! Size of seed for sampling bounds -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grove

open Supply

variable {I : Type} {M : Machine I} {D : Type}

structure Fits (G : Grove M) (F : Face) (n : ℕ) (x : G.V × D) : Prop where
  narrow (j : F) : |(G.sheet x).tag.width j| ≤ n
  light : rank M G.hedge.st.U (G.sheet x).box < n

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grove
