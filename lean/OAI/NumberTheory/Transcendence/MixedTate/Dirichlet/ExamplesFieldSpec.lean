module

public import OAI.NumberTheory.Transcendence.MixedTate.OverOne

/-! Corollary recorded in prose after thm:dirichlet. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

def WithDirichlet : Prop :=
  AlgebraicIndependent F1
    (Sum.elim (fun i : DLIndex.Nontriv => i.1.val) Hoffman.genS)

end OAI.NumberTheory.Transcendence.MixedTate
