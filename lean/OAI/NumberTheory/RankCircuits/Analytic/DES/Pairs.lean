module

public import OAI.NumberTheory.RankCircuits.Leaf.Prob
public import OAI.NumberTheory.RankCircuits.Cash
public import OAI.NumberTheory.RankCircuits.Tally

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Leaf Tally

def pairs (t : Finset ℝ) := (t ×ˢ t).filter fun p => p.1 < p.2

lemma mem_pairs {t : Finset ℝ} {p} :
    p ∈ pairs t ↔ p.1 ∈ t ∧ p.2 ∈ t ∧ p.1 < p.2 := by simp [pairs,and_assoc]

lemma pairs_empty : pairs ∅ = ∅ := by simp [pairs]

lemma pairs_singleton (a) : pairs {a} = ∅ := by simp [pairs]

lemma pairs_add {t : Finset ℝ} {a} (ha : ∀ i ∈ t, i < a)
    {A : Type*} [AddCommMonoid A] (f : ℝ × ℝ → A) :
    ∑ p ∈ pairs (insert a t), f p =
      (∑ i ∈ t, f (i,a)) + ∑ p ∈ pairs t, f p := by
  have han : a ∉ t := fun h => (ha a h).false
  have u : pairs (insert a t) = (t ×ˢ {a}) ∪ pairs t := by
    ext ⟨i,j⟩
    simp only [mem_pairs, Finset.mem_insert, Finset.mem_union, Finset.mem_product,
      Finset.mem_singleton]
    grind
  rw [u, Finset.sum_union (by
    simp only [Finset.disjoint_left, Finset.mem_product, Finset.mem_singleton, mem_pairs]
    grind), Finset.sum_product]
  simp

lemma pairs_expand (t : Finset ℝ) {A : Type*} [AddCommMonoid A] (f : ℝ → ℝ → A) :
    (∑ p ∈ pairs t, (f p.1 p.2 + f p.2 p.1)) + ∑ i ∈ t, f i i =
      ∑ i ∈ t, ∑ j ∈ t, f i j := by
  induction t using Finset.induction_on_max with
  | empty => simp [pairs_empty]
  | insert a t ha ih =>
    have han : a ∉ t := fun h => (ha a h).false
    rw [pairs_add ha]
    simp only [Finset.sum_insert han]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib (s := t), ← ih]
    abel

lemma pairs_cross (t : Finset ℝ) (a b : ℝ → ℝ) :
    (∑ p ∈ pairs t, (a p.1 * b p.2 + a p.2 * b p.1)) =
      ∑ i ∈ t, a i * ((∑ j ∈ t, b j) - b i) := by
  simp_rw [mul_sub, Finset.mul_sum]
  rw [Finset.sum_sub_distrib, eq_sub_iff_add_eq]
  exact pairs_expand t (fun i j => a i * b j)

lemma pairs_cost (t : Finset ℝ) (a : ℝ → ℝ) (ha : ∀ i ∈ t, 0 ≤ a i) :
    (∑ p ∈ pairs t, a p.1 * a p.2) ≤ (∑ i ∈ t, a i)^2 := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun p hp _ =>
    mul_nonneg (ha _ (Finset.mem_product.mp hp).1) (ha _ (Finset.mem_product.mp hp).2)

private lemma realization {A : Type*} (t : Finset ℝ) (q : ℝ → Prob A) :
    ∃ P : Prob (ℝ → A),
      (∀ i ∈ t, ∀ f : A → ℝ, P.avg (fun x => f (x i)) = (q i).avg f) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j → ∀ f : A → A → ℝ,
        P.avg (fun x => f (x i) (x j)) = (q i).avg (fun a => (q j).avg (f a))) := by
  induction t using Finset.induction_on_max with
  | empty => exact ⟨(q 0).map fun a _ => a, by simp⟩
  | insert a t ha ih =>
    obtain ⟨P,h,g⟩ := ih
    refine ⟨(P.prod (q a)).map (fun z j => if j = a then z.2 else z.1 j), ?_, ?_⟩
    · intro i hi f
      rw [Prob.avg_map, Prob.avg_prod]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [Prob.avg_const]
      · simpa [(ha _ hi).ne, Prob.avg_const] using h _ hi f
    · intro i hi j hj lt f
      have hi' : i ∈ t := (Finset.mem_insert.mp hi).resolve_left
        (lt.trans_le ((Finset.mem_insert.mp hj).elim Eq.le (fun h => (ha _ h).le))).ne
      rw [Prob.avg_map, Prob.avg_prod]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa [(ha _ hi').ne] using h _ hi' (fun x => (q j).avg (f x))
      · simpa [(ha _ hi').ne,(ha _ hj).ne, Prob.avg_const] using g _ hi' _ hj lt f

lemma mix_pairs {A : Type*} (t : Finset ℝ) (q : ℝ → Prob A)
    (f : ℝ → ℝ → A → A → ℝ) {c : ℝ}
    (h : ∀ x : ℝ → A, c ≤ ∑ p ∈ pairs t, f p.1 p.2 (x p.1) (x p.2)) :
    c ≤ ∑ p ∈ pairs t, (q p.1).avg (fun a => (q p.2).avg (f p.1 p.2 a)) := by
  obtain ⟨P,_,g⟩ := realization t q
  refine (P.le_avg h).trans_eq ((P.avg_sum _ _).trans ?_)
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hi,hj,lt⟩ := mem_pairs.mp hp
  exact g _ hi _ hj lt _

end OAI.NumberTheory.RankCircuits.DES
