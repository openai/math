module

public import OAI.RepresentationTheory.Langlands.Mirabolic.API
public import OAI.RepresentationTheory.Langlands.Mirabolic.RS
public import OAI.RepresentationTheory.Langlands.Mirabolic.EmbeddingAPI
import OAI.RepresentationTheory.Langlands.Mirabolic.Geometry
import OAI.RepresentationTheory.Langlands.Mirabolic.Formula.Rich
import OAI.RepresentationTheory.Langlands.Mirabolic.PCusp
import OAI.RepresentationTheory.Langlands.Mirabolic.Unique
import OAI.RepresentationTheory.Langlands.Mirabolic.Model
import OAI.RepresentationTheory.Langlands.Mirabolic.Formula

public section

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands

attribute [local instance] simpleRad

theorem theory : Theory := by
  constructor
  · intro K _ _ _ n hn π τ ψ hψ
    obtain ⟨_⟩ := geometry (K := K)
    exact pairing hn π τ hψ
  · intro K _ _ _ n π _ ψ
    obtain ⟨_⟩ := geometry (K := K)
    exact wh_cusp

theorem embeddingTheory : EmbeddingTheory := by
  constructor
  · intro _ _ _ _ ψ _
    exact Formula.test ψ
  · intro K _ _ _ n π ψ hψ
    obtain ⟨_⟩ := geometry (K := K)
    exact lift_test hψ
  · intro K _ _ _ n π ψ hψ hc hw L j hj
    obtain ⟨_⟩ := geometry (K := K)
    obtain ⟨f,hf⟩ := Formula.test ψ (1 : MGL n K)
    exact onto_cusp hψ hc hw hj f hf
  · intro K _ _ _ _ _ n π τ ψ hψ hπ hτ L hL M hM dn _ dg ν _ hq B hb
    obtain ⟨_⟩ := geometry (K := K)
    exact Formula.pairing_formula hq (Formula.rich hq) hb hπ hτ hL hM
      (lift_test hψ _ hL) (lift_test (by simpa using hψ) _ hM)

theorem uniqueness : Uniqueness := by
  constructor
  intro K _ _ _ n m d h hm ψ hψ π τ
  obtain ⟨_⟩ := geometry (K := K)
  exact rs_unique h hm hψ

end OAI.RepresentationTheory.Langlands.Mirabolic
