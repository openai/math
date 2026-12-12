module

public import OAI.NumberTheory.Transcendence.Shared.LinearDisjoint
public import OAI.NumberTheory.Transcendence.Shared.Logs
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tate
public import OAI.NumberTheory.Transcendence.Groups.RSys.Period

/-! Specification for paper 2 `prop:overlap`. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups RSys.Pred

/-- Kummer period ring, called ℛ_J in the paper. -/
noncomputable def logRing : Subalgebra qbar ℂ :=
  Algebra.adjoin qbar (insert (tatePeriod⁻¹) (logSpace : Set ℂ))

structure OverlapResult (one mt : RSys.Pred qbar HT) : Prop where
  free_variables : ∃ (ι : Type) (t : ι → ℂ),
    (∀ i, ∃ (b : FI) (X : HSys b), mt X ∧ ∃ j k, X.P j k = t i) ∧
    AlgebraicIndependent (periodField one) t ∧
    periodRing mt = logRing ⊔ Algebra.adjoin qbar (Set.range t) ∧
    periodRing one ⊔ periodRing mt = periodRing one ⊔ Algebra.adjoin qbar (Set.range t) ∧
    periodField mt = logField ⊔ IntermediateField.adjoin qbar (Set.range t)
  /-- Both rings contain logRing; multiplication is an isomorphism from the tensor
  product over it to the compositum (`.disjoint.mulMap`). -/
  tensor : Subalgebra.LinearDisjointOver logRing (periodRing one) (periodRing mt)
  ring_intersection : periodRing one ⊓ periodRing mt = logRing
  disjoint : IntermediateField.LinearDisjointOver logField (periodField one) (periodField mt)
  intersection : periodField one ⊓ periodField mt = logField

end OAI.NumberTheory.Transcendence.MixedTate
