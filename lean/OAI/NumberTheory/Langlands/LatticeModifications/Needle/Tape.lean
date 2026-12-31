module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bind
public import OAI.NumberTheory.Langlands.LatticeModifications.BookMap

/-!
# Tape a book at a literal sub-book
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac


variable {K : Ac.{0}} [Tensor K] {α : Type} [DecidableEq α]

variable {F D : Finset α} {b c : Book K α}

namespace Tape

section
variable (b : Book K α) (X : Finset α → K) (i : ∀ A, IsoA (X A) (b.v A))

private def book : Book K α where
  v := X
  unit := b.unit ≫ₐ (i _).inv
  mul A B C := (i A).hom ⊗ₐ (i B).hom ≫ₐ b.mul A B C ≫ₐ (i C).inv

private lemma hom (F : Finset α) : Book.IsHom F (book b X i) b (fun A => (i A).hom) where
  unit := by simp [book]
  mul _ _ := by simp [book]

private lemma strong (s : b.Strong F) : (book b X i).Strong F where
  toValid := (hom b X i F).valid s.toValid (fun _ => (i _).hom_isIso.cancel_right.mp)
  mul_iso h sub := ((i _).tensor (i _)).hom_isIso.seq ((s.mul_iso h sub).seq (i _).inv_isIso)

end

variable (f : ∀ A, Mor (c.v A) (b.v A))

private lemma patch (A : Finset α) (hf : A ⊆ D → (f A).IsIso) :
    ∃ (X : K) (i : IsoA X (b.v A)), A ⊆ D → ArrowEq i.hom (f A) := by
  by_cases h : A ⊆ D
  · exact ⟨_,(hf h).iso,fun _ => .rfl⟩
  exact ⟨_,.refl _,fun e => (h e).elim⟩

omit [Tensor K] in
private lemma cancel {X Y X' Y' Z : K} {f : Mor X Y} {f' : Mor X' Y'}
    {g : Mor Y Z} {g' : Mor Y' Z}
    (i : g.IsIso) (e : ArrowEq g g') (q : ArrowEq (f ≫ₐ g) (f' ≫ₐ g')) :
    ArrowEq f f' := by
  cases e.src; cases q.src
  exact .ofEq (i.cancel_right.mp (e.eq ▸ q.eq))

lemma stick (s : b.Strong F) (hf : Book.IsHom D c b f)
    (hi : ∀ A, A ⊆ D → (f A).IsIso) (sub : D ⊆ F) :
    ∃ (d : Book K α) (i : ∀ A, IsoA (d.v A) (b.v A)), d.Strong F ∧
      Book.IsHom F d b (fun A => (i A).hom) ∧
      Book.Agrees D d c ∧ (∀ A, A ⊆ D → ArrowEq (i A).hom (f A)) := by
  choose X i eq using fun A => patch f A (hi A)
  have h := hom b X i F
  refine ⟨_,i,strong _ _ _ s,h, ⟨fun k => (eq _ k).src,?_,?_⟩,eq⟩
  · apply cancel (i _).hom_isIso (eq _ (Finset.empty_subset _))
    erw [h.unit,hf.unit]
    exact .rfl
  intro A B C j k
  apply cancel (i _).hom_isIso (eq _ k)
  erw [h.mul j (k.trans sub),hf.mul j k]
  exact ((eq _ (j.left.trans k)).tensor (eq _ (j.right.trans k))).seq .rfl

end Tape

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
