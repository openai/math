module

public import OAI.NumberTheory.Langlands.Hyper.Res
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Locally

/-!
# Comparing two locally-true formulations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Hyper

variable {k : Type} [CommRing k] {D : Display k} {X : D.Test}
  {P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop}

lemma locally_iff_loc : Locally X P ↔ Loc D.J P :=
  ⟨fun h => ⟨_, h, fun _ _ hf => Locally.holds hf⟩,
    fun ⟨_, hS,h⟩ => Locally.of_sieve hS h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

