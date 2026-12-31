module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Throw

/-!
# Propagating a pin on a grain
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K] {α : Type} [DecidableEq α]

/-- A pitch puts a pin on each packet of the carrier book, for one grain. -/
abbrev Pitch (b : Book K α) (Y : K) := ∀ H, Throw Y (b.v H)

variable {b : Book K α} {Y : K}

namespace Pitch

structure Good (F : Finset α) (j : α) (x : Pitch b Y) : Prop where
  sharp {H} : H ⊆ F → j ∈ H → (x H).Sharp
  joins {A B C} : CatWords A B C → C ⊆ F → j ∈ A →
    Throw.Lax (b.mul A B C) ((x A).pad _) (x C)

open Classical in
private def expand {j : α} (x : Throw Y (b.v {j})) : Pitch b Y :=
  fun H =>
    if h : (b.mul {j} (H \ {j}) H).IsIso then (x.pad _).carry h.iso else ⟨0,0⟩

variable {A B C F : Finset α} {j : α}

variable (s : b.Strong F) (x : Throw Y (b.v {j}))
include s

private lemma once (h : CatWords {j} B A) (sub : A ⊆ F) :
    Throw.Lax (b.mul {j} B A) (x.pad _) (expand x A) := by
  rcases h.sdiff.symm with rfl
  simp only [expand,dite_eq_left (s.mul_iso h sub)]
  exact Throw.lax_carry _ (s.mul_iso h sub).iso

/-- Extend from singleton pitch. Compare RotorSet.extend. -/
lemma grow (sharp : x.Sharp) (hj : j ∈ F) :
    ∃ y : Pitch b Y, Good F j y ∧ y {j} = x := by
  refine ⟨expand x, ⟨?_,?_⟩, ?_⟩
  · intro A sub hj
    have p := cat_sdiff (Finset.singleton_subset_iff.mpr hj)
    exact (once s x p sub).transport (s.mul_iso p sub) (Throw.sharp_pad sharp _)
  · intro A B C h sub hj
    have p := cat_sdiff (Finset.singleton_subset_iff.mpr hj)
    have q := cat_sdiff (p.left.trans h.left)
    have r : CatWords (A \ {j}) B (C \ {j}) := by
      apply deg_cat
      apply add_left_cancel (a := deg {j})
      rw [← add_assoc, p.add, h.add, q.add]
    have sub' := h.left.trans sub
    refine ((once s x p sub').pad (aid (b.v B))).cancel
      ((tRight _).map_isIso (s.mul_iso p sub')) ?_
    rw [s.assoc p h r q sub]
    exact (x.lax_assoc ..).seq ((x.lax_id.pad _).seq (once s x q sub))
  have sub := Finset.singleton_subset_iff.mpr hj
  have e : CatWords {j} ∅ {j} := ⟨by simp, by simp⟩
  have g := (x.lax_id.pad b.unit).seq (once s x e sub)
  rw [s.runit sub] at g
  exact g.unique (IsoA.hom_isIso _) x.lax_unit

end Pitch

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
