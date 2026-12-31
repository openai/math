module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Deck

/-!
# Criterion for site maps from a quotient
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

namespace Deck

variable {G : Type} [Group G] (S : Deck D G)

/-- It suffices to check on arrows of tag 1. -/
theorem isSiteMap (F : DisplayMap S.quot E)
    (h : ∀ {X Y : D.Test} (f : X ⟶ Y), IsFlatMap (baseMap f) → Cartesian f →
      Cartesian (F.map (S.incl.map f))) : IsSiteMap F := by
  suffices hh : ∀ {X Y : D.Test} (f : S.incl.obj X ⟶ S.incl.obj Y),
      IsFlatMap (baseMap f) → Cartesian f → Cartesian (F.map f) from
    ⟨fun {X Y f} => @hh (S.up X) (S.up Y) f⟩
  intro X Y f
  generalize ht : S.tag f = t
  obtain ⟨g,rfl⟩ := S.factor _ _ ht
  intro hf hc
  have iso : IsIso (F.map (S.shift t X)) := by
    change IsIso (F.functor.map (S.shift t X))
    infer_instance
  rw [F.map_comp]
  refine (Cartesian.of_iso _).comp (h _ (by simpa using hf) (S.cartesian_of_incl ?_))
  rw [← IsIso.inv_hom_id_assoc (S.shift t X) (S.incl.map g)]
  exact (Cartesian.of_iso _).comp hc

end Deck

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
