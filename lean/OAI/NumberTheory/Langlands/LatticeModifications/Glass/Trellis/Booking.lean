module


public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Trellis

/-!
# Nonoverlapping reservations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Trellis

open Filter
set_option autoImplicit false

variable {ι A : Type}

open scoped Classical

private lemma partitionSmall (q : Finset ℕ) {m l : ℕ} (h : l*m ≤ q.card) :
    ∃ t : Fin l → Finset ℕ,
      (∀ j, t j ⊆ q ∧ (t j).card = m) ∧
      ∀ j j' x, x ∈ t j → x ∈ t j' → j = j' := by
  obtain ⟨e⟩ : Nonempty (Fin l × Fin m ↪ q) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  refine ⟨fun j => Finset.univ.image (fun i => (e (j, i)).val), fun j => ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
    exact (e _).prop
  · rw [Finset.card_image_of_injective _ (by
      intro i i' eq
      exact (Prod.mk.inj (e.injective (Subtype.ext eq))).2)]
    simp
  · intro j j' x hx hx'
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, _, eq⟩ := Finset.mem_image.mp hx'
    exact (Prod.mk.inj (e.injective (Subtype.ext eq))).1.symm

/-- Occupies one branch. -/
def Books {B : Type} (r : Trellis ι A) (branch : A → B) :=
  ∃ b, ∀ a, a ∈ r.localSet ↔ branch a = b

variable [Fintype ι] {B : Type}

lemma rent (branch : A → B) {r : Trellis ι A} (all : r.All)
    {n m : A → ι → ℕ} (h : r.Counts n)
    (l : ι → ℕ) (fits : ∀ a i, l i * m a i ≤ n a i) :
    ∃ t : (B × (∀ i, Fin (l i))) → Trellis ι A,
      (∀ j, (t j).Books branch ∧ (t j).Counts m ∧ (t j).seats ⊆ r.seats) ∧
      ∀ j j' x, x ∈ (t j).seats → x ∈ (t j').seats → j = j' := by
  choose q cq disj using fun a i =>
    partitionSmall _ ((fits a i).trans_eq (h a (all a) i).symm)
  refine ⟨fun j => ⟨r.localSet.filter (fun a => branch a = j.1), fun a i => q a i (j.2 i)⟩,
    fun j => ⟨⟨j.1, fun a => Finset.mem_filter.trans (and_iff_right (all a))⟩,
      fun a _ i => (cq a i _).2,
      mono (Finset.filter_subset ..) (fun a _ i => (cq a i _).1)⟩, ?_⟩
  intro j j' x hx hx'
  obtain ⟨ha, hc⟩ := mem_seats.mp hx
  obtain ⟨ha', hc'⟩ := mem_seats.mp hx'
  exact Prod.ext ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp ha').2)
    (funext fun i => disj x.1 i _ _ _ (hc i) (hc' i))

lemma bookSmall [Fintype B] [Nonempty B] (branch : A → B) {r : Trellis ι A} (all : r.All)
    {n m : A → ι → ℕ} (h : r.Counts n) (fits : ∀ a, m a ≤ n a)
    (w : A → ℝ) :
    ∃ t : Trellis ι A, t.Books branch ∧ t.Counts m ∧ t.seats ⊆ r.seats ∧
      Fintype.card B * ∑ x ∈ t.seats, w x.1 ≤
        ∑ a ∈ r.localSet, (∏ i, (m a i : ℝ)) * w a := by
  obtain ⟨t, eq, sub, ht⟩ := shrink h (fun a _ => fits a)
  let E a := (∏ i, (m a i : ℝ)) * w a
  let ls b := r.localSet.filter (fun a => branch a = b)
  obtain ⟨b, -, small⟩ := Finset.exists_min_image Finset.univ
    (fun b => ∑ a ∈ ls b, E a) Finset.univ_nonempty
  have inc : ls b ⊆ t.localSet := eq.symm ▸ Finset.filter_subset ..
  have ht' : (trim t (ls b)).Counts m := fun a ha => ht a (inc ha)
  refine ⟨trim t (ls b), ⟨b, fun a => Finset.mem_filter.trans (and_iff_right (all a))⟩,
    ht', (mono (r := trim t (ls b)) (r' := t) inc (fun _ _ _ => le_rfl)).trans sub, ?_⟩
  rw [sum ht' w]
  calc
    _ = ∑ _ : B, (∑ a ∈ ls b, E a) := by simp; rfl
    _ ≤ ∑ b, ∑ a ∈ ls b, E a := Finset.sum_le_sum small
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) E

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Trellis

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Trellis

set_option autoImplicit false
open scoped Classical

variable {K : Type} [Fintype K] [DecidableEq K]

lemma lottery {X D J : K → Type} [∀ k, Fintype (J k)] [∀ k, Nonempty (J k)]
    (s : ∀ k, Finset (X k)) (ok : ∀ k, D k → Prop) (v : ∀ k, D k → Finset (X k))
    (pool : ∀ k, ∃ ticket : J k → D k,
      (∀ j, ok k (ticket j) ∧ v k (ticket j) ⊆ s k) ∧
      ∀ j j' x, x ∈ v k (ticket j) → x ∈ v k (ticket j') → j = j')
    {c : (∀ k, X k) → ℝ} (hc : ∀ x ∈ Fintype.piFinset s, 0 ≤ c x) :
    ∃ t : ∀ k, D k, (∀ k, ok k (t k) ∧ v k (t k) ⊆ s k) ∧
      (∏ k, (Fintype.card (J k) : ℝ)) *
        ∑ x ∈ Fintype.piFinset (fun k => v k (t k)), c x ≤
      ∑ x ∈ Fintype.piFinset s, c x := by
  choose ticket good disj using pool
  let sets (j : ∀ k, J k) := Fintype.piFinset (fun k => v k (ticket k (j k)))
  obtain ⟨j, -, small⟩ := Finset.exists_min_image Finset.univ
    (fun j => ∑ x ∈ sets j, c x) Finset.univ_nonempty
  refine ⟨fun k => ticket k (j k), fun k => good k _, ?_⟩
  change _ * (∑ x ∈ sets j, c x) ≤ _
  calc
    _ = ∑ _ : ∀ k, J k, ∑ x ∈ sets j, c x := by simp [Fintype.card_pi]
    _ ≤ ∑ j, ∑ x ∈ sets j, c x := Finset.sum_le_sum small
    _ ≤ _ := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x hx _ => hc x hx)
        intro x hx
        obtain ⟨j, -, hx⟩ := Finset.mem_biUnion.mp hx
        exact Fintype.mem_piFinset.mpr fun k =>
          (good k _).2 (Fintype.mem_piFinset.mp hx k)
      · intro j _ j' _ ne
        exact Finset.disjoint_left.mpr fun _ both₁ both₂ =>
          ne (funext fun k => disj k _ _ _
            (Fintype.mem_piFinset.mp both₁ k) (Fintype.mem_piFinset.mp both₂ k))

variable {ι : Type} [Fintype ι] {A B : K → Type} [∀ k, Fintype (B k)] [∀ k, Nonempty (B k)]

lemma lots (branch : ∀ k, A k → B k) {r : ∀ k, Trellis ι (A k)}
    (all : ∀ k, (r k).All)
    {n m : ∀ k, A k → ι → ℕ} (h : ∀ k, (r k).Counts (n k))
    {l : K → ι → ℕ} (pos : ∀ k i, 0 < l k i)
    (fits : ∀ k a i, l k i * m k a i ≤ n k a i)
    {c : (∀ k, Seat ι (A k)) → ℝ} (hc : ∀ x ∈ Fintype.piFinset (fun k => (r k).seats), 0 ≤ c x) :
    ∃ t : ∀ k, Trellis ι (A k),
      (∀ k, ((t k).Books (branch k) ∧ (t k).Counts (m k)) ∧ (t k).seats ⊆ (r k).seats) ∧
      (∏ k, (Fintype.card (B k) : ℝ) * ∏ i, (l k i : ℝ)) *
        ∑ x ∈ Fintype.piFinset (fun k => (t k).seats), c x ≤
      ∑ x ∈ Fintype.piFinset (fun k => (r k).seats), c x := by
  have : ∀ k i, Nonempty (Fin (l k i)) := fun k i => ⟨⟨0, pos k i⟩⟩
  simpa [Fintype.card_pi] using lottery (J := fun k => B k × (∀ i, Fin (l k i)))
    _ (fun k t => Books t (branch k) ∧ t.Counts (m k)) (fun _ => seats)
    (fun k => by simp only [and_assoc]; exact rent _ (all k) (h k) (l k) (fits k)) hc

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Trellis
