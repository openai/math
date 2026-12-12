module

public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Index
public import OAI.NumberTheory.Transcendence.MixedTate.MZVField

/-! Dirichlet L-value family, independence statement. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

/-- `thm:dirichlet` when F = F₁. -/
structure DirichletOver (F : IntermediateField qbar ℂ) : Prop where
  all : AlgebraicIndependent F DLIndex.val
  nontriv : AlgebraicIndependent ↥(F ⊔ mzvField) (fun i : DLIndex.Nontriv => i.1.val)

end OAI.NumberTheory.Transcendence.MixedTate
