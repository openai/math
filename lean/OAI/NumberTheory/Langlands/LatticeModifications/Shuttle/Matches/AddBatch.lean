module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Batch
public import OAI.NumberTheory.Langlands.TriSum

/-!
# Additive batches
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open CategoryTheory DG

open Limits
open scoped ZeroObject

variable {C D : TriCat.{0}}

/-- Closed under (chosen) finite sums. -/
structure Stack (p : C → Prop) : Prop where
  zero : p 0
  pair {X Y} : p X → p Y → p (X ⊞ Y)

variable {p q : C → Prop}

lemma Stack.and (a : Stack p) (b : Stack q) : Stack (fun X => p X ∧ q X) :=
  ⟨⟨a.zero,b.zero⟩,fun x y => ⟨a.pair x.1 y.1, b.pair x.2 y.2⟩⟩

lemma stable_stack (h : C.Stable p) : Stack p :=
  ⟨h.zero, h.mid (C.biprod_tri _ _).ext⟩

lemma Stack.lift {J : Type} [Finite J] (a : Stack p)
    (X : J → C) (x : ∀ j, p (X j)) {Y} (f : ∀ j, X j ⟶ Y) :
    ∃ A, ∃ g : A ⟶ Y, p A ∧ ∀ j, ∃ h, h ≫ g = f j := by
  classical
  have aux (s : Finset J) : ∃ A, ∃ g : A ⟶ Y, p A ∧ ∀ j ∈ s, ∃ h, h ≫ g = f j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,0,a.zero,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨A,g,b,k⟩ := ih
      refine ⟨_,biprod.desc (f j) g,a.pair (x j) b, ?_⟩
      intro i m
      rcases Finset.mem_insert.mp m with u | u
      · subst i; exact ⟨biprod.inl,by simp⟩
      · obtain ⟨h,e⟩ := k i u; exact ⟨h ≫ biprod.inr,by simp [e]⟩
  let := Fintype.ofFinite J
  simpa using aux Finset.univ

private lemma susp_pair {X X' Y Y'} (i : C.susp X X') (j : C.susp Y Y') :
    C.susp (X ⊞ Y) (X' ⊞ Y') :=
  (i.ext.biprod j.ext).susp (by
    rw [IsZero.iff_id_eq_zero]
    apply biprod.hom_ext <;> exact (isZero_zero _).eq_of_tgt _ _)

lemma shift_pair (X Y : C) (n : ℤ) :
    Nonempty (C.shift (X ⊞ Y) n ≅ C.shift X n ⊞ C.shift Y n) := by
  induction n using TriCat.shift_ind
  · simp; exact ⟨Iso.refl _⟩
  · exact (C.susp_shift _ _).iso_iff (susp_pair (C.susp_shift _ _) (C.susp_shift _ _))

def FitsShift (p : C → Prop) (F : C ⥤ D) (n : ℤ) (X : D) : Prop :=
  ∃ Y, p Y ∧ Nonempty (F.obj Y ≅ D.shift X n)

lemma Stack.fitsShift (h : Stack p) (F : C ⥤ D) [F.Additive] (n : ℤ) :
    Stack (FitsShift p F n) where
  zero := by
    have z : IsZero (D.shift 0 n) := by
      induction n using TriCat.shift_ind
      · simp; exact isZero_zero _
      · exact (D.susp_shift _ _).isZero_iff.symm
    exact ⟨_,h.zero,⟨(F.map_isZero (isZero_zero _)).iso z⟩⟩
  pair := by
    rintro X Y ⟨A,a,⟨i⟩⟩ ⟨B,b,⟨j⟩⟩
    have := preservesBinaryBiproducts_of_preservesBinaryProducts F
    exact ⟨_,h.pair a b, ⟨F.mapBiprod .. ≪≫ biprod.mapIso i j ≪≫ (shift_pair _ _ _).some.symm⟩⟩

lemma stack_batch : Stack (Batch p) :=
  ⟨.zero,.mid (C.biprod_tri _ _).ext⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
