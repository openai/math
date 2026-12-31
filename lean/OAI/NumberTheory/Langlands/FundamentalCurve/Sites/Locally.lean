module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesSite

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


variable {k : Type} [CommRing k] {D : Display k}

/-- Largest sieve where a property holds. -/
def whereSieve (X : D.Test) (P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop) : Sieve X where
  arrows _ f := ∀ ⦃Z⦄ (g : Z ⟶ _), P (g ≫ f)
  downward_closed := by
    intro Y Z f hf g W h
    rw [← Category.assoc]
    exact hf _

/-- Some covering sieve satisfies a property throughout. -/
def Locally (X : D.Test) (P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop) : Prop := whereSieve X P ∈ D.J X

namespace Locally
variable {X : D.Test} {P Q : ∀ ⦃Y⦄, (Y ⟶ X) → Prop}

theorem holds {Y : D.Test} {f : Y ⟶ X} (h : whereSieve X P f) : P f := by
  simpa using h (𝟙 Y)

theorem of_sieve {S : Sieve X} (hs : S ∈ D.J X) (h : ∀ ⦃Y⦄ (f : Y ⟶ X), S f → P f) :
    Locally X P :=
  D.J.superset_covering (by
    intro Y f hf Z g
    exact h _ (S.downward_closed hf g)) hs

theorem all (h : ∀ ⦃Y⦄ (f : Y ⟶ X), P f) : Locally X P :=
  of_sieve (D.J.top_mem X) (fun _ f _ => h f)

theorem mono (h : Locally X P) (h' : ∀ ⦃Y⦄ (f : Y ⟶ X), P f → Q f) : Locally X Q :=
  of_sieve h (fun _ f hf => h' f (holds hf))

theorem pull (h : Locally X P) {Y} (f : Y ⟶ X) : Locally Y (fun _ g => P (g ≫ f)) :=
  of_sieve (D.J.pullback_stable f h) (fun _ _ h => holds h)

theorem bind (h : Locally X P)
    (h' : ∀ ⦃Y⦄ (f : Y ⟶ X), P f → Locally Y (fun _ g => Q (g ≫ f))) :
    Locally X Q := by
  refine D.J.transitive h _ (fun Y f hf => ?_)
  apply D.J.superset_covering _ (h' f (holds hf))
  intro Z g hg W i
  rw [← Category.assoc]
  exact hg i

theorem and (h : Locally X P) (h' : Locally X Q) : Locally X (fun _ f => P f ∧ Q f) :=
  of_sieve (D.J.intersection_covering h h') (fun _ _ hf => ⟨holds hf.1, holds hf.2⟩)

end Locally

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
