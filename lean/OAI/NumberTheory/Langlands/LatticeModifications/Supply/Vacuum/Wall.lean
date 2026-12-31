module

import OAI.NumberTheory.Langlands.StringDiagramTactic

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Voice
public import OAI.NumberTheory.Langlands.Dominance

/-!
# Shifting a multiplier on right or left
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


open scoped Ac
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert

variable {N : Ac.{0}} [Tensor N] {X X' Y Y' Z Z' D E A B : N}

/-- Multiplication comparison after shifting second argument. -/
def Right (f : Mor (X ⊗ₒ Y) Z) (g : Mor (X ⊗ₒ Y') Z')
    (z : Mor (Z ⊗ₒ D) (Z' ⊗ₒ D)) : Prop :=
  ∃ y : Mor (Y ⊗ₒ D) (Y' ⊗ₒ D), (tAssoc ..).inv ≫ₐ f ▷ₐ D ≫ₐ z = one g y

/-- Multiplication comparison after shifting first argument. -/
def Left (f : Mor (X ⊗ₒ Y) Z) (g : Mor (X' ⊗ₒ Y) Z')
    (z : Mor (Z ⊗ₒ D) (Z' ⊗ₒ D)) : Prop :=
  Right ((tBraid ..).hom ≫ₐ f) ((tBraid ..).hom ≫ₐ g) z

lemma Right.book {α : Type} [DecidableEq α] {P Q R S T V W : Finset α}
    {b : Book N α} (k : b.Valid W)
    (a : CatWords P Q S) (d : CatWords S R V) (e : CatWords Q R T)
    (h : V ⊆ W) (v : Spigot (b.v R)) :
    Right (b.mul P Q S) (b.mul P T V) (one (b.mul S R V) v.val) := by
  have l : CatWords P T V := deg_cat (by rw [← e.add,← add_assoc,a.add,d.add])
  refine ⟨one (b.mul Q R T) v.val, ?_⟩

  rw [one_left,k.assoc a d e l h]
  unfold one
  strings

lemma Left.book {α : Type} [DecidableEq α] {P Q R S T V W : Finset α}
    {b : Book N α} (k : b.Valid W)
    (a : CatWords P Q S) (d : CatWords S R V) (e : CatWords P R T)
    (h : V ⊆ W) (v : Spigot (b.v R)) :
    Left (b.mul P Q S) (b.mul T Q V) (one (b.mul S R V) v.val) := by
  have l : CatWords Q T V := deg_cat (by rw [← e.add, ← add_assoc,a.symm.add,d.add])
  rw [Left,←k.braid a.symm (d.left.trans h),← k.braid l h]
  exact Right.book k a.symm d e h v

variable {f : Mor (X ⊗ₒ Y) Z} {z : Mor (Z ⊗ₒ D) (Z' ⊗ₒ D)}

lemma Right.post {g : Mor (X ⊗ₒ Y') Z'} (r : Right f g z)
    {u : Mor (A ⊗ₒ D) (B ⊗ₒ D)}
    {a : Mor Z A} {b : Mor Z' B}
    (k : a ▷ₐ D ≫ₐ u = z ≫ₐ b ▷ₐ D) :
    Right (f ≫ₐ a) (g ≫ₐ b) u := by
  obtain ⟨y, h⟩ := r
  refine ⟨y, ?_⟩
  rw [wr_seq,Mor.seq_assoc,k,←one_post,← h,Mor.seq_assoc,Mor.seq_assoc]

lemma Left.post {g : Mor (X' ⊗ₒ Y) Z'} (r : Left f g z)
    {u : Mor (A ⊗ₒ D) (B ⊗ₒ D)}
    {a : Mor Z A} {b : Mor Z' B}

    (k : a ▷ₐ D ≫ₐ u = z ≫ₐ b ▷ₐ D) :
    Left (f ≫ₐ a) (g ≫ₐ b) u := by
  rw [Left,←Mor.seq_assoc,←Mor.seq_assoc]
  exact Right.post r k

/-- Through any input equipped with the extra spectator. -/
lemma right_one {g : Mor (X ⊗ₒ Y') Z'} {y : Mor (Y ⊗ₒ D) (Y' ⊗ₒ D)}
    (k : (tAssoc ..).inv ≫ₐ f ▷ₐ D ≫ₐ z = one g y)
    (p : Mor A (Y ⊗ₒ D ⊗ₒ E)) :
    one f p ≫ₐ (tAssoc ..).inv ≫ₐ z ▷ₐ E ≫ₐ (tAssoc ..).hom =
    one g (feed y (p ≫ₐ (tAssoc ..).inv)) := by
  rw [one_feed, ← k]
  unfold one
  strings

/-- Through any input; used pointwise in row. -/
lemma Left.lift {g : Mor (X' ⊗ₒ Y) Z'} (k : Left f g z)
    (p : Mor A (Y ⊗ₒ E)) :
    ∃ a : Mor ((X ⊗ₒ A) ⊗ₒ D) ((X' ⊗ₒ A) ⊗ₒ D),
      one f p ▷ₐ D ≫ₐ (flip ..).hom ≫ₐ z ▷ₐ E ≫ₐ (flip ..).inv =
        a ≫ₐ one g p ▷ₐ D := by
  obtain ⟨x,h⟩ := k
  refine ⟨(flip ..).hom ≫ₐ x ▷ₐ A ≫ₐ (flip ..).inv, ?_⟩

  trans (flip ..).hom ≫ₐ (X ⊗ₒ D) ◁ₐ p ≫ₐ (tAssoc ..).inv ≫ₐ
    ((tBraid ..).hom ≫ₐ (tAssoc ..).inv ≫ₐ ((tBraid ..).hom ≫ₐ f) ▷ₐ D ≫ₐ z) ▷ₐ E ≫ₐ
    (flip ..).inv
  · dsimp only [one,flip,IsoA.trans,IsoA.tensor,IsoA.symm,IsoA.refl]
    strings
  · rw [h]
    dsimp only [one,flip,IsoA.trans,IsoA.tensor,IsoA.symm,IsoA.refl]
    strings


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
