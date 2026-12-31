module

public import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Horizontal split descent

We compare two candidate presentations `f`, `g` with common target.
Suppose we can horizontally split both along **the same maps**
between targets, through a new pair `f'`, `g'`.
And split in the reverse direction too.
If this new pair agrees (up to isomorphism on the source),
then agreement of `f` with a prescribed monic presentation
is equivalent to agreement of `g` with that presentation.
For this it suffices to require monicity against endomorphisms
of the source (useful outside a heart).

No compatibility between the two directions of splitting is assumed;
nor any compatibility between a splitting and the isomorphism
matching the new pair.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Concord

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C]
variable {X X' A A' B B' D : C}

/-- Same presentation up to source isomorphism. -/
def Presents (f : A ⟶ X) (g : B ⟶ X) : Prop :=
  ∃ i : A ≅ B, i.hom ≫ g = f

theorem Presents.symm {f : A ⟶ X} {g : B ⟶ X} (h : Presents f g) : Presents g f := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i.symm, i.inv_hom_id_assoc _⟩

theorem Presents.trans {f : A ⟶ X} {g : B ⟶ X} {m : D ⟶ X}
    (h : Presents f g) (k : Presents g m) : Presents f m := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  exact ⟨i ≪≫ j, by rw [Iso.trans_hom, assoc, hj, hi]⟩

theorem presents_iff_of_zero {f : A ⟶ X} {g : B ⟶ X} {m : D ⟶ X}
    (h : IsZero A) (k : IsZero B) : Presents f m ↔ Presents g m := by
  have p : Presents f g := ⟨h.iso k, h.eq_of_src _ _⟩
  exact ⟨p.symm.trans, p.trans⟩

variable [Preadditive C]

/-- Monic against endomorphisms of the source. -/
def EndMono (f : A ⟶ X) : Prop :=
  ∀ e : A ⟶ A, e ≫ f = 0 → e = 0

/-- Split a presentation through another along given arrows on targets. -/
def Split (f : A ⟶ X) (f' : A' ⟶ X') {n : ℕ}
    (s : Fin n → (X ⟶ X')) (t : Fin n → (X' ⟶ X)) : Prop :=
  ∃ (u : Fin n → (A ⟶ A')) (v : Fin n → (A' ⟶ A)),
    (∑ i, u i ≫ v i) = 𝟙 A ∧ (∀ i, u i ≫ f' = f ≫ s i) ∧ (∀ i, v i ≫ f = f' ≫ t i)

/-- Split both presentations with common arrows on targets. -/
def Common (f : A ⟶ X) (g : B ⟶ X) (f' : A' ⟶ X') (g' : B' ⟶ X') : Prop :=
  ∃ (n : ℕ) (s : Fin n → (X ⟶ X')) (t : Fin n → (X' ⟶ X)),
    Split f f' s t ∧ Split g g' s t

variable {f : A ⟶ X} {f' : A' ⟶ X'} {g : B ⟶ X} {g' : B' ⟶ X'} {m : D ⟶ X}

theorem Presents.endMono (h : Presents f g) (hg : EndMono g) : EndMono f := by
  obtain ⟨i, rfl⟩ := h
  intro e he
  rw [← cancel_epi i.inv, ← cancel_mono i.hom, comp_zero, zero_comp]
  exact hg _ (by rw [assoc, assoc, he, comp_zero])

theorem EndMono.cancel (hf : EndMono f) (e : A ⟶ A) (he : e ≫ f = f) : e = 𝟙 A :=
  sub_eq_zero.mp (hf _ (by rw [Preadditive.sub_comp, he, id_comp, sub_self]))

theorem Split.endMono {n : ℕ} {s : Fin n → (X ⟶ X')} {t : Fin n → (X' ⟶ X)}
    (h : Split f f' s t) (hf' : EndMono f') : EndMono f := by
  obtain ⟨u, v, hsum, hu, _⟩ := h
  intro e he
  have hblock (i j : Fin n) : v i ≫ e ≫ u j = 0 :=
    hf' _ (by rw [assoc, assoc, hu, ← assoc e, he, zero_comp, comp_zero])
  have hrow (i : Fin n) : v i ≫ e = 0 := by
    rw [← comp_id (v i ≫ e), ← hsum, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [← assoc, assoc (v i), hblock, zero_comp]
  rw [← id_comp e, ← hsum, Preadditive.sum_comp']
  exact Finset.sum_eq_zero fun i _ => by rw [hrow, comp_zero]

theorem Common.swap (h : Common f g f' g') : Common g f g' f' := by
  obtain ⟨n, s, t, hf, hg⟩ := h
  exact ⟨n, s, t, hg, hf⟩

theorem Common.factor (h : Common f g f' g') (h' : Presents f' g') :
    ∃ i : A ⟶ B, i ≫ g = f := by
  obtain ⟨n, s, t, ⟨u, v, hsum, _, hf⟩, ⟨_, w, _, _, hg⟩⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨∑ i, u i ≫ k.hom ≫ w i, ?_⟩
  rw [← id_comp f, ← hsum, Preadditive.sum_comp', Preadditive.sum_comp']
  exact Finset.sum_congr rfl fun i _ => by rw [assoc, hg, hf, ← assoc k.hom, hk]

/-- Both arrows factor through each other and both are end-monic;
hence the factorization morphisms are mutually inverse. -/
theorem Common.descend (h : Common f g f' g') (back : Common f' g' f g)
    (h' : Presents f' g') (hm : EndMono m) (hfm : Presents f m) : Presents g m := by
  obtain ⟨i, hi⟩ := h.factor h'
  obtain ⟨j, hj⟩ := h.swap.factor h'.symm
  obtain ⟨_, _, _, _, hsplit⟩ := h
  obtain ⟨_, _, _, hback, _⟩ := back
  have hf := hfm.endMono hm
  have hg := hsplit.endMono (h'.symm.endMono (hback.endMono hf))
  let l : B ≅ A :=
    ⟨j, i, hg.cancel _ (by rw [assoc, hi, hj]), hf.cancel _ (by rw [assoc, hj, hi])⟩
  exact Presents.trans ⟨l, hj⟩ hfm

theorem Common.compare (h : Common f g f' g') (back : Common f' g' f g)
    (h' : Presents f' g') (hm : EndMono m) : Presents f m ↔ Presents g m :=
  ⟨h.descend back h' hm, h.swap.descend back.swap h'.symm hm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Concord
