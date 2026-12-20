module

public import OAI.NumberTheory.ShaAV.AV.Basic

/-!
# Simple abelian varieties

We only need simplicity in the form: every proper closed subgroup is finite.
-/

public section

namespace SAV.AV

/-- Nontrivial; every proper closed subgroup is finite. -/
class Simple (X : AV) : Prop where
  nontrivial : Nontrivial X
  finite (H : AddSubgroup X) (hc : X.IsClosed H) (hne : H ≠ ⊤) : (H : Set X).Finite

variable {X Y : AV}

/-- Simplicity passes along a continuous additive isomorphism. -/
lemma simple_of_equiv [X.Simple] (e : X ≃+ Y)
    (he : ∀ s, Y.IsClosed s → X.IsClosed (e ⁻¹' s)) :
    Y.Simple where
  nontrivial := by
    have : Nontrivial X := Simple.nontrivial
    exact e.injective.nontrivial
  finite H hc hne := by
    have hpre := Simple.finite (X := X) (H.comap e.toAddMonoidHom) (he _ hc) (by
      intro h
      apply hne
      refine top_unique fun y _ ↦ ?_
      obtain ⟨x, rfl⟩ := e.surjective y
      change x ∈ H.comap e.toAddMonoidHom
      rw [h]
      trivial)
    exact (hpre.image e).subset fun y hy ↦ by
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, hy, rfl⟩

end SAV.AV
