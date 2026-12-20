module

public import OAI.NumberTheory.RankCircuits.Aero.Issue

/-! # Assets on hand -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {M : Type*} [AddCommMonoid M] {x y z : M}

/-- Given x, also have y on hand. -/
def Hand (x y : M) : Prop := x + y = x

lemma Hand.eq (h : Hand x y) : x + y = x := h

lemma hand_zero : Hand x 0 := add_zero _

lemma Hand.add (h : Hand x y) (g : Hand x z) : Hand x (y + z) := by rw [Hand, ← add_assoc,h.eq,g.eq]

lemma Hand.more (h : Hand x y) : Hand (x + z) y := by rw [Hand, add_right_comm,h.eq]

lemma Hand.before (h : Hand x y) : Hand (z + x) y := by rw [add_comm]; exact h.more

lemma Hand.trans (h : Hand x y) (g : Hand y z) : Hand x z := by
  rw [Hand,← h.eq,add_assoc,g.eq]

lemma Hand.map (h : Hand x y) {N F : Type*} [AddCommMonoid N]
    [FunLike F M N] [AddMonoidHomClass F M N] (f : F) : Hand (f x) (f y) := by
  rw [Hand,← map_add,h.eq]

lemma hand_sum {I : Type*} {s : Finset I} {f : I → M}
    (h : ∀ i ∈ s, Hand x (f i)) : Hand x (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hand_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

variable [PartialOrder M] [IsOrderedAddMonoid M]

lemma Hand.take (h : Hand x y) (g : z ≤ y) : x + z ≤ x :=
  (add_le_add le_rfl g).trans h.eq.le

lemma Hand.pay (h : Hand x y) {c} (g : z ≤ y + c) : x + z ≤ x + c :=
  (add_le_add le_rfl g).trans (by rw [← add_assoc,h.eq])

lemma Hand.free (h : Hand x y) (hz : 0 ≤ z) (g : z ≤ y) : Hand x z :=
  le_antisymm (h.take g) (le_add_of_nonneg_right hz)

lemma Hand.use (h : Hand x y) (hz : 0 ≤ x) : y ≤ x := by
  nth_rw 1 [← h.eq]
  exact le_add_of_nonneg_left hz

variable {S K A : Type} [Field K] {P : Market S K} [CommSemiring A] [Algebra K A]

lemma Stock.hand {x : Asset P A} (hx : Stock x) : Hand x x :=
  hx.free hx le_rfl
