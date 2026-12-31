module

public import OAI.NumberTheory.Langlands.Prism.Prism
import OAI.NumberTheory.Langlands.BTEnergy

/-!
# Rebasing a prism

A prism has canonical copies based at every point in a complete BT
space. The characteristic property is that points specialized are
no further apart than the origins. Construction and results in
`PrismRebaseProof`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prism

variable {X : Type*} [Lattice X] [Ranked X] [BT X]
    {L : Type*} [CompleteLattice L] [Ranked L] {o p q : X}

/-- The two prisms are rebased versions of one another. -/
def Rebases (R : Prism L o) (S : Prism L p) : Prop :=
  ∀ ⦃F : Score L⦄, F.L2 → d₂ (R.send F) (S.send F) ≤ d₂ o p

variable {R : Prism L o} {S : Prism L p}

lemma Rebases.symm (h : R.Rebases S) : S.Rebases R :=
  fun _ hf => (d₂_comm ..).trans_le ((h hf).trans_eq (d₂_comm ..))

lemma rebases_self (R : Prism L o) : R.Rebases R :=
  fun _ _ => by simp

end OAI.NumberTheory.Langlands.Prism
