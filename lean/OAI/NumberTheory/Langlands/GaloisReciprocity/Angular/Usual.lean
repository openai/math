module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Compare
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# High-probability events in finite sets
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Usual

variable {A B : Type*} {p q : A → Prop} {ε δ : ℝ}

lemma of_all (h : ∀ x, p x) : Usual 0 p := by
  simp [Usual, h]

lemma mono (hp : Usual ε p) (he : ε ≤ δ) : Usual δ p :=
  hp.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

lemma equiv_iff (e : B ≃ A) : Usual ε (fun x => p (e x)) ↔ Usual ε p := by
  unfold Usual
  rw [Nat.card_congr e]
  have he : {a | ¬p (e a)} = e ⁻¹' {a | ¬p a} := rfl
  rw [he, Set.ncard_preimage_of_injective_subset_range e.injective
    (by rw [e.surjective.range_eq]; exact Set.subset_univ _)]

lemma equiv (hp : Usual ε p) (e : B ≃ A) : Usual ε (fun x => p (e x)) :=
  (equiv_iff e).mpr hp

lemma imp [Finite A] (hp : Usual ε p) (h : ∀ x, p x → q x) : Usual ε q :=
  le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard fun x => mt (h x))) hp

lemma and [Finite A] (hp : Usual ε p) (hq : Usual δ q) :
    Usual (ε+δ) (fun x => p x ∧ q x) := by
  unfold Usual
  have he : {x | ¬(p x ∧ q x)} = {x | ¬p x} ∪ {x | ¬q x} := Set.ext fun _ => not_and_or
  rw [he, add_mul]
  refine le_trans ?_ (add_le_add hp hq)
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (Set.ncard_union_le _ _)

lemma iff_sum [Fintype A] [DecidablePred p] :
    Usual ε p ↔ ∑ x, (if ¬p x then (1 : ℝ) else 0) ≤ ε * Fintype.card A := by
  have e : {x | ¬p x} = ↑(Finset.univ.filter (fun x => ¬p x)) := by ext; simp
  rw [Usual, e, Set.ncard_coe_finset, Nat.card_eq_fintype_card, ← Finset.sum_filter]
  simp

lemma fiber [Finite A] [Finite B] {p : A × B → Prop}
    (h : ∀ a, Usual ε (fun b => p (a,b))) : Usual ε p := by
  classical
  cases nonempty_fintype A
  cases nonempty_fintype B
  rw [iff_sum, Fintype.sum_prod_type]
  exact le_trans (Finset.sum_le_sum (fun a _ => iff_sum.mp (h a)))
    (by simp [mul_left_comm])

lemma snd [Finite A] [Finite B] (hp : Usual ε p) :
    Usual ε (fun x : B × A => p x.2) :=
  fiber (fun _ => hp)

lemma fst [Finite A] [Finite B] (hp : Usual ε p) :
    Usual ε (fun x : A × B => p x.1) :=
  hp.snd.equiv (Equiv.prodComm _ _)

lemma fiber' [Finite A] [Finite B] {p : A × B → Prop}
    (h : ∀ b, Usual ε (fun a => p (a,b))) : Usual ε p :=
  (equiv_iff (Equiv.prodComm _ _)).mp (fiber h)

lemma eval [Finite A] [Finite B] (hp : Usual ε p) (i : B) :
    Usual ε (fun x : B → A => p (x i)) := by
  classical
  exact hp.fst.equiv (Equiv.piSplitAt i (fun _ => A))

lemma all [Finite A] [Finite B] {p : B → A → Prop}
    (h : ∀ i, Usual ε (p i)) :
    Usual (Nat.card B * ε) (fun a => ∀ i, p i a) := by
  classical
  have hs (s : Finset B) : Usual (s.card * ε) (fun a => ∀ i ∈ s, p i a) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.card_empty, Nat.cast_zero, zero_mul]
      exact of_all (by simp)
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      simpa only [Finset.forall_mem_insert] using (h i).and ih
  cases nonempty_fintype B
  simpa [Nat.card_eq_fintype_card] using hs Finset.univ

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Usual
