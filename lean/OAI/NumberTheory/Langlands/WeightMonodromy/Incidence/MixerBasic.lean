module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Mixer
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.BalanceBasic
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Mixed erasure calculus
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Finset Function

variable {L ι κ α Ω : Type*} [Lattice L] [BoundedOrder L] [Fintype ι]
variable {r : L → ℝ} {m : ι → ℝ} {ε : ℝ}

namespace Mixer

lemma finset_union (M : Mixer Ω r m ε) {i : ι} {s : α → Set Ω} {t : Set Ω}
    (a : Finset α) {X : α → L} {w : α → ℝ}
    (hd : Pairwise (fun j k => Disjoint (s j) (s k)))
    (ht : ∀ j ∈ a, s j ⊆ t)
    (hx : ∀ j ∈ a, M.accepts i (s j) (X j) (w j)) :
    M.accepts i t (a.sup X) (∑ j ∈ a, w j) := by
  classical
  induction a using Finset.induction generalizing t with
  | empty =>
    rw [sup_empty, sum_empty]
    exact M.empty ..
  | @insert j a hj ih =>
    rw [sup_insert, sum_insert hj]
    refine M.mono (Set.union_subset (ht j (mem_insert_self ..))
      (Set.sdiff_subset (t := s j))) ?_
    refine M.union ?_ (hx j (mem_insert_self ..))
      (ih ?_ fun k hk => hx k (mem_insert_of_mem hk))
    · exact Set.disjoint_left.mpr fun _ h h' => h'.2 h
    · intro k hk z hz
      refine ⟨ht k (mem_insert_of_mem hk) hz, ?_⟩
      exact Set.disjoint_left.mp (hd (show k ≠ j from fun h => hj (h ▸ hk))) hz

namespace Compatible

variable {M : Mixer Ω r m ε} {s t : Set Ω}
variable {E : ι → κ → L} {w : ι → κ → ℝ}
variable {F : ι → α → L} {v : ι → α → ℝ}

theorem estimate (h : M.Compatible s E w) (a : ι → Finset κ) :
    |r (univ.sup fun i => (a i).sup (E i)) -
     ∑ i, min (m i) (∑ j ∈ a i, w i j)| ≤ ε :=
  M.estimate fun i => M.mono (Set.subset_univ _) (h i _)

theorem estimate_pair (h : M.Compatible s E w) (h' : M.Compatible t F v)
    (hd : Disjoint s t) (a : ι → Finset κ) (b : ι → Finset α) :
    |r (univ.sup fun i => (a i).sup (E i) ⊔ (b i).sup (F i)) -
     ∑ i, min (m i) ((∑ j ∈ a i, w i j) + ∑ j ∈ b i, v i j)| ≤ ε :=
  M.estimate fun i => M.mono (Set.subset_univ _) (M.union hd (h i _) (h' i _))

theorem mono (h : M.Compatible s E w) (hst : s ⊆ t) : M.Compatible t E w :=
  fun i J => M.mono hst (h i J)

theorem group [Fintype κ] (h : M.Compatible s E w) (g : κ → α) :
    M.Compatible s (fun i => groupSup g (E i)) (fun i => groupSum g (w i)) := by
  classical
  intro i J
  rw [sup_groupSup, sum_groupSum]
  exact h i _

theorem sum (h : M.Compatible s E w) (h' : M.Compatible t F v)
    (hd : Disjoint s t) :
    M.Compatible (s ∪ t) (fun i => Sum.elim (E i) (F i)) (fun i => Sum.elim (w i) (v i)) := by
  intro i J
  rw [← J.toLeft_disjSum_toRight, sup_disjSum, sum_disjSum]
  exact M.union hd (h i _) (h' i _)

set_option backward.isDefEq.respectTransparency.types false in
theorem sigma {β : α → Type*} {E : ∀ j, ι → β j → L} {w : ∀ j, ι → β j → ℝ}
    {s : α → Set Ω}
    (h : ∀ j, M.Compatible (s j) (E j) (w j))
    (hd : Pairwise (fun j k => Disjoint (s j) (s k))) :
    M.Compatible (⋃ j, s j) (fun i (p : Sigma β) => E p.1 i p.2)
      (fun i p => w p.1 i p.2) := by
  classical
  intro i J
  let a := J.image Sigma.fst
  let b (j : α) := J.preimage (Sigma.mk j) (by
    intro _ _ _ _ eq
    exact eq_of_heq (Sigma.mk.inj eq).2)
  have e : J = a.sigma b := by
    ext ⟨j, k⟩
    simp only [mem_sigma, b, mem_preimage]
    exact (and_iff_right_of_imp (fun hmem => mem_image_of_mem Sigma.fst hmem)).symm
  rw [e, sup_sigma, sum_sigma]
  exact M.finset_union a hd (fun j _ => Set.subset_iUnion _ j) (fun j _ => h j i _)

end Compatible
end Mixer

theorem throughput_apply [DecidableEq ι] (m : ι → ℝ) (π : κ → ι) (w : κ → ℝ)
    (s : Finset κ) :
    throughput m π w s = ∑ i, min (m i) (∑ j ∈ s with π j = i, w j) := by
  unfold throughput
  refine sum_congr rfl fun i _ => ?_
  congr

theorem Mixer.erasure (M : Mixer Ω r m ε)
    {E : κ → L} {w : κ → ℝ} {π : κ → ι}
    (h : ∀ (i : ι) (J : Finset κ), (∀ j ∈ J, π j = i) →
      M.accepts i Set.univ (J.sup E) (∑ j ∈ J, w j)) :
    Erasure r m π E w ε := by
  classical
  intro s
  have e : s.sup E = univ.sup fun i => ({j ∈ s | π j = i}).sup E := by
    refine le_antisymm (Finset.sup_le fun j hj => ?_)
      (Finset.sup_le fun _ _ => sup_mono (filter_subset ..))
    refine le_trans ?_ (le_sup (mem_univ (π j)))
    exact le_sup (mem_filter.mpr ⟨hj, rfl⟩)
  rw [e, throughput_apply]
  exact M.estimate fun i => h i _ fun _ hj => (mem_filter.mp hj).2

theorem Mixer.Compatible.erasure {M : Mixer Ω r m ε} {s : Set Ω}
    {E : ι → κ → L} {w : ι → κ → ℝ} (h : M.Compatible s E w) :
    Erasure r m Prod.fst (uncurry E) (uncurry w) ε := by
  refine M.erasure fun i J hJ => ?_
  let f : κ ↪ ι × κ := Embedding.sectR i κ
  let a := J.preimage f f.injective.injOn
  have e : J = a.map f := by
    ext ⟨j, k⟩
    simp only [a, mem_map, mem_preimage]
    constructor
    · intro hj
      obtain rfl : j = i := hJ _ hj
      exact ⟨k, hj, rfl⟩
    · rintro ⟨_, hm, eq⟩
      exact eq ▸ hm
  rw [e, sup_map, sum_map]
  exact M.mono (Set.subset_univ _) (h i a)

theorem Erasure.group [Fintype κ] {π : α → ι} {f : κ → α}
    {E : κ → L} {w : κ → ℝ} (h : Erasure r m (π ∘ f) E w ε) :
    Erasure r m π (groupSup f E) (groupSum f w) ε := by
  classical
  intro s
  have e : throughput m π (groupSum f w) s =
      throughput m (π ∘ f) w {j | f j ∈ s} := by
    simp only [throughput_apply, sum_groupSum, mem_filter, comp_apply, filter_filter]
  rw [sup_groupSup, e]
  exact h _

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
