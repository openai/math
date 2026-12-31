module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Jacket
import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Tape
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.LatticeModifications.Book.TensorBookValid

/-!
# Sewing a jacket
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K] {α : Type} [DecidableEq α]

namespace Jacket

variable {F D : Finset α} {p b : Book K α}

private structure Trim (D : Finset α) (p : Book K α) (u : ∀ A, Mor (tUnit K) (p.v A)) : Prop where
  iso {A} : A ⊆ D → (u A).IsIso
  one : u ∅ = p.unit
  mul {A B C} : CatWords A B C → C ⊆ D →
    u A ⊗ₐ u B ≫ₐ p.mul A B C = (tLUnit _).hom ≫ₐ u C

private lemma Trim.hom {u} (t : Trim D p u) (b : Book K α) :
    Book.IsHom D b (b.tensor p) (fun A => add _ (u A)) where
  unit := by
    rw [t.one]
    change b.unit ≫ₐ (tRUnit _).inv ≫ₐ _ = (tLUnit _).inv ≫ₐ b.unit ⊗ₐ p.unit
    strings
  mul {A B C} h s := by
    change b.mul A B C ≫ₐ add _ (u C) =
      _ ≫ₐ (tInterchange ..).hom ≫ₐ b.mul A B C ⊗ₐ p.mul A B C
    unfold add tInterchange
    let X := b.v A ⊗ₒ b.v B
    calc
      _ = (tRUnit X).inv ≫ₐ b.mul A B C ⊗ₐ ((tLUnit _).inv ≫ₐ (tLUnit _).hom ≫ₐ u C) := by
        dsimp [X]; strings
      _ = _ := by
        rw [← t.mul h s]
        dsimp [X]; strings

private lemma emptyMul (s : p.Strong F) :
    p.unit ⊗ₐ p.unit ≫ₐ p.mul ∅ ∅ ∅ = (tLUnit _).hom ≫ₐ p.unit := by
  calc
    _ = (tUnit _) ◁ₐ p.unit ≫ₐ p.unit ▷ₐ _ ≫ₐ p.mul ∅ ∅ ∅ := by strings
    _ = _ := by rw [s.lunit (Finset.empty_subset _)]; strings

private lemma takes (F D : Finset α) : Book.Takes F F (· \ D) where
  sub h := Finset.sdiff_subset.trans h
  cat h _ := ⟨h.disj.mono Finset.sdiff_subset Finset.sdiff_subset, by rw [← h.eq]; ext; simp; tauto⟩

private lemma trims (s : p.Strong F) (D : Finset α) :
    ∃ u, Trim D (p.pull (· \ D) (takes F D).empty) u := by
  have pick (A : Finset α) :
      ∃ u : Mor (tUnit K) (p.v (A \ D)), A ⊆ D → ArrowEq u p.unit := by
    by_cases h : A ⊆ D
    · rw [Finset.sdiff_eq_empty_iff_subset.mpr h]
      exact ⟨_,fun _ => .rfl⟩
    exact ⟨0,fun g => (h g).elim⟩
  choose u a using pick
  refine ⟨u,fun h => (a _ h).isIso s.unit_iso,
    ((a _ (Finset.empty_subset _)).trans (p.pull_unit ..).symm).eq,?_⟩
  intro A B C h k
  have eq {A : Finset α} (ha : A ⊆ D) := Finset.sdiff_eq_empty_iff_subset.mpr ha
  have m := p.mul_congr (eq (h.left.trans k)) (eq (h.right.trans k)) (eq k)
  exact ArrowEq.transfer (((a _ (h.left.trans k)).tensor (a _ (h.right.trans k))).seq m)
    (ArrowEq.rfl.seq (a _ k)) (emptyMul s)

/-- Put spectators on the desired new grains. -/
lemma sew (b : Book K α) (s : b.Strong F) (sub : D ⊆ F) (X : α → K) :
    ∃ w : Jacket b, Good F D w ∧ Fits D X w := by
  let t := takes F D
  let p := (tensorBook X).pull (· \ D) t.empty
  have q := tensorBook.strong X F
  have str : p.Strong F :=
    ⟨q.toValid.pull t,fun h k => q.mul_iso (t.cat h k) (t.sub k)⟩
  obtain ⟨u,h⟩ : ∃ u, Trim D p u := trims q D
  have iso {A} (ha : A ⊆ D) : (add (b.v A) (u A)).IsIso :=
    (IsoA.inv_isIso _).seq ((tLeft _).map_isIso (h.iso ha))
  obtain ⟨n,i,s',hom,ag,eq⟩ := Tape.stick _ (s.tensor str) (h.hom b) (fun _ => iso) sub
  refine ⟨⟨p,n,i⟩,⟨str,s',hom,ag,fun k => ⟨_,eq _ k⟩⟩,⟨?_⟩⟩
  intro j hj
  change Nonempty (IsoA (X j) ((tensorBook X).v ({j} \ D)))
  rw [show ({j} : Finset α) \ D = {j} from Finset.sdiff_eq_self_of_disjoint (by simpa)]
  exact ⟨tensorBook.one X j⟩

end Jacket

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
