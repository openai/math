module

public import OAI.NumberTheory.ShaAV.AV.Basic
public import OAI.NumberTheory.ShaAV.Statement.AbVar

/-!
# Interface to the projectivization lemma

We transfer from arbitrary abelian varieties to classical projective
coordinates, equivariantly on ℂ-points.
-/

public section

namespace SAV

class HasProjectiveModel : Prop where
  exists_model {k : Type} [Field k] (A : AbVar k) [Algebra k ℂ] :
    ∃ (X : AV) (e : A.Point ℂ ≃+ X), ∀ (σ : ℂ ≃ₐ[k] ℂ) (p : A.Point ℂ),
      X.coord (e (A.map σ.toAlgHom p)) = σ ∘ X.coord (e p)

end SAV
