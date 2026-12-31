module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bind
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Rotor sets

A system of tensor multipliers bundled into a common carrier. "Turning"
a chosen rotor spits out its output while preserving the carrier. We
axiomatize coherence only for a split with that rotor on the left.

Includes the construction from single-rotor data, using `tensorBook` for
the carrier.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {α : Type} {N : Ac.{0}} [Tensor N]

/-- System of multipliers. -/
structure RotorSet (Y : α → N) where
  /-- Carrier for any sub-inventory of rotors. -/
  book : Book N α
  /-- Turn a rotor (used only if `j ∈ A`). -/
  turn (A : Finset α) (j : α) : Mor (book.v A) (Y j ⊗ₒ book.v A)

namespace RotorSet

open CategoryTheory.Langlands

section
variable {P A B C D : N}

/-- Add spectator. -/
def pad (x : Mor A (P ⊗ₒ A)) (D : N) : Mor (A ⊗ₒ D) (P ⊗ₒ A ⊗ₒ D) :=
  x ▷ₐ D ≫ₐ (tAssoc _ _ _).hom

/-- Transport along an isomorphism. -/
def carry (x : Mor A (P ⊗ₒ A)) (e : IsoA A B) : Mor B (P ⊗ₒ B) :=
  e.inv ≫ₐ x ≫ₐ P ◁ₐ e.hom

/-- Intertwines. -/
def Carries (f : Mor A B) (x : Mor A (P ⊗ₒ A)) (y : Mor B (P ⊗ₒ B)) : Prop :=
  f ≫ₐ y = x ≫ₐ P ◁ₐ f

theorem carries_carry (x : Mor A (P ⊗ₒ A)) (e : IsoA A B) :
    Carries e.hom x (carry x e) :=
  e.hom_inv_seq _

theorem carries_aid (x : Mor A (P ⊗ₒ A)) : Carries (aid A) x x := by simp [Carries]

theorem carries_assoc (x : Mor A (P ⊗ₒ A)) (B C : N) :
    Carries (tAssoc A B C).hom (pad (pad x B) C) (pad x (B ⊗ₒ C)) := by
  simp only [Carries, pad, wr_seq, Mor.seq_assoc]
  rw [tPentagon, raₐ% tAssoc_nat₁]

theorem carries_runit (x : Mor A (P ⊗ₒ A)) : Carries (tRUnit A).hom (pad x _) x := by
  simp only [Carries, pad, Mor.seq_assoc, tAssoc_tRUnit, tRUnit_nat]

variable {f : Mor A B} {g : Mor B C} {x : Mor A (P ⊗ₒ A)}
  {y y' : Mor B (P ⊗ₒ B)} {z : Mor C (P ⊗ₒ C)}

theorem Carries.seq (h : Carries f x y) (k : Carries g y z) :
    Carries (f ≫ₐ g) x z := by
  unfold Carries at *
  rw [Mor.seq_assoc, k, raₐ% h, wl_seq]

theorem Carries.cancel (h : Carries f x y) (hf : f.IsIso) (k : Carries (f ≫ₐ g) x z) :
    Carries g y z := by
  unfold Carries at *
  apply hf.cancel_left.mp
  rw [← Mor.seq_assoc, k, raₐ% h, wl_seq]

theorem Carries.unique (h : Carries f x y) (hf : f.IsIso) (k : Carries f x y') :
    y = y' :=
  hf.cancel_left.mp (Eq.trans h (Eq.symm k))

theorem Carries.tensor (h : Carries f x y) (g : Mor C D) :
    Carries (f ⊗ₐ g) (pad x C) (pad y D) := by
  unfold Carries at *
  rw [pad, pad, ← raₐ% tMap_seq, h, Mor.seq_aid,
      Mor.seq_assoc, ← tAssoc_nat, ← raₐ% tMap_seq, Mor.aid_seq]

end

variable [DecidableEq α] {X Y : α → N} {A B C F : Finset α}

/-- Coherence on the given inventory. -/
structure Valid (R : RotorSet Y) (F : Finset α) : Prop where
  strong : R.book.Strong F
  link {A B C : Finset α} {j} : CatWords A B C → C ⊆ F → j ∈ A →
    R.book.mul A B C ≫ₐ R.turn C j =
    R.turn A j ▷ₐ R.book.v B ≫ₐ (tAssoc _ _ _).hom ≫ₐ Y j ◁ₐ R.book.mul A B C

theorem Valid.carries {R : RotorSet Y} (r : R.Valid F) (h : CatWords A B C)
    (s : C ⊆ F) {j} (hj : j ∈ A) :
    Carries (R.book.mul A B C) (pad (R.turn A j) _) (R.turn C j) := by
  rw [Carries, r.link h s hj, pad, Mor.seq_assoc]

end RotorSet

variable [DecidableEq α] {A B C : Finset α}

theorem cat_sdiff (h : A ⊆ B) : CatWords A (B \ A) B :=
  CatWords.symm ⟨Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h⟩

theorem CatWords.sdiff (h : CatWords A B C) : C \ A = B := by
  apply deg_injective
  rw [deg_sd h.left, ← h.add, add_sub_cancel_left]

namespace RotorSet

variable {X Y : α → N} {F : Finset α} {j : α}

section

variable (b : Book N α) (x : ∀ j, Mor (b.v {j}) (Y j ⊗ₒ b.v {j}))

open Classical in
/-- Extend from singleton multipliers. -/
def extend : RotorSet Y where
  book := b
  turn A j :=
    if h : (b.mul {j} (A \ {j}) A).IsIso then carry (pad (x j) _) h.iso else 0

variable {b}

theorem carries_extend (s : b.Strong F) (h : CatWords {j} B A) (sub : A ⊆ F) :
    Carries (b.mul {j} B A) (pad (x j) _) ((extend b x).turn A j) := by
  rcases h.sdiff.symm with rfl
  simp only [extend, dite_eq_left (s.mul_iso h sub)]
  exact carries_carry _ (s.mul_iso h sub).iso

theorem extend_single (s : b.Strong F) (hj : j ∈ F) :
    (extend b x).turn {j} j = x j := by
  have e : CatWords {j} ∅ {j} := ⟨by simp, by simp⟩
  have sub := Finset.singleton_subset_iff.mpr hj
  have p := ((carries_aid (x j)).tensor b.unit).seq (carries_extend x s e sub)
  rw [s.runit sub] at p
  exact p.unique (IsoA.hom_isIso _) (carries_runit _)

theorem carries_extend_mul (s : b.Strong F) (h : CatWords A B C)
    (sub : C ⊆ F) (hj : j ∈ A) :
    Carries (b.mul A B C) (pad ((extend b x).turn A j) _) ((extend b x).turn C j) := by
  have p := cat_sdiff (Finset.singleton_subset_iff.mpr hj)
  have q := cat_sdiff (p.left.trans h.left)
  have r : CatWords (A \ {j}) B (C \ {j}) := by
    apply deg_cat
    apply add_left_cancel (a := deg {j})
    rw [← add_assoc, p.add, h.add, q.add]
  have sub' := h.left.trans sub
  refine ((carries_extend x s p sub').tensor (aid (b.v B))).cancel
    ((tRight _).map_isIso (s.mul_iso p sub')) ?_
  rw [s.assoc p h r q sub]
  exact (carries_assoc ..).seq (((carries_aid _).tensor _).seq (carries_extend x s q sub))

theorem extend_valid (s : b.Strong F) : (extend b x).Valid F where
  strong := s
  link h sub hj :=
    Eq.trans (carries_extend_mul x s h sub hj) (Mor.seq_assoc ..)

end

variable (f : ∀ j, Mor (X j) (Y j ⊗ₒ X j))

/-- The system associated to single-rotor data. -/
def make : RotorSet Y :=
  extend (tensorBook X) fun j => carry (f j) (tensorBook.one X j)

theorem make_book : (make f).book = tensorBook X := rfl

theorem make_valid (F : Finset α) : (make f).Valid F :=
  extend_valid _ (tensorBook.strong ..)

theorem make_single (j : α) :
    (tensorBook.one X j).hom ≫ₐ (make f).turn {j} j =
      f j ≫ₐ Y j ◁ₐ (tensorBook.one X j).hom := by
  unfold make
  rw [extend_single _ (tensorBook.strong X {j}) (Finset.mem_singleton_self j)]
  exact carries_carry (f j) (tensorBook.one X j)

end RotorSet

end OAI.NumberTheory.Langlands.LatticeModifications
