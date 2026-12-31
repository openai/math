module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Window

/-!
# Prices in a commuting slab
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open CategoryTheory DG Filter

variable {I : Type} {U : UFrame I}
  {ι κ η : Type} {L : Lab ι} {M : Lab κ} {N : Lab η}
  {C D E : DGCat.{0}}

/-- A commutative square towards two books; bottom side a uniformly
priced family. -/
structure Slab (U : UFrame I) (A : I → Venue L) (B : I → Venue M) (T : C ⟶ D)
    (v : C ⟶ (Catalog.family U A).book.C)
    (w : D ⟶ (Catalog.family U B).book.C)
    (f : ∀ i, (A i).C ⟶ (B i).C) : Prop where
  cheap : Catalog.Cheap U A B f
  eq : T ≫ w = v ≫ (Catalog.family U A).bup.send (Catalog.family U B).bup id f

namespace Slab

variable {A : I → Venue L} {B : I → Venue M} {H : I → Venue N}
  {T : C ⟶ D} {S : D ⟶ E}
  {v : C ⟶ (Catalog.family U A).book.C}
  {w : D ⟶ (Catalog.family U B).book.C}
  {z : E ⟶ (Catalog.family U H).book.C}
  {f f' : ∀ i, (A i).C ⟶ (B i).C} {g : ∀ i, (B i).C ⟶ (H i).C}
  [Price.InitialAPI] [BookLaw]

lemma congr (p : Slab U A B T v w f) (h : ∀ᶠ i in U.f, f i = f' i) :
    Slab U A B T v w f' := by
  have c := p.cheap.congr h
  refine ⟨c,?_⟩
  rw [p.eq,p.cheap.uniq c.via h]

lemma comp (p : Slab U A B T v w f) (q : Slab U B H S w z g) :
    Slab U A H (T ≫ S) v z (fun i => f i ≫ g i) := by
  have c := p.cheap.trans q.cheap
  refine ⟨c,?_⟩
  rw [Category.assoc, q.eq, ← Category.assoc, p.eq, Category.assoc,
    c.uniq (p.cheap.via.trans q.cheap.via) (.of_forall fun _ => rfl)]

end Slab
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
