module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Balanced
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith

/-!
# Elementary balance calculus

Criteria using upper bounds and detection. Regrouping.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Finset

variable {L : Type*} [Lattice L] [BoundedOrder L] {r : L → ℝ}
variable {ι κ : Type*} {ε ε' : ℝ}

namespace IsRank

variable (hr : IsRank r)
include hr

lemma nonneg (x : L) : 0 ≤ r x := hr.bot ▸ hr.mono bot_le

lemma sup_le (x y : L) : r (x ⊔ y) ≤ r x + r y := by
  rw [← hr.modular]; exact le_add_of_nonneg_right (hr.nonneg _)

lemma finset_sup_le (s : Finset ι) (V : ι → L) :
    r (s.sup V) ≤ ∑ i ∈ s, r (V i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [sup_empty, hr.bot, sum_empty, le_refl]
  | @insert i s hi ih =>
    rw [sup_insert, sum_insert hi]
    exact (hr.sup_le _ _).trans (add_le_add le_rfl ih)

end IsRank

section full

variable {V : ι → L} {m : ι → ℝ}

theorem Capped.nonneg (h : Capped r V m) (hr : IsRank r) (i : ι) : 0 ≤ m i :=
  (hr.nonneg _).trans (h i)

theorem Capped.sup_le (h : Capped r V m) (hr : IsRank r) (s : Finset ι) :
    r (s.sup V) ≤ ∑ i ∈ s, m i :=
  (hr.finset_sup_le s V).trans <| sum_le_sum fun i _ => h i

namespace Balanced

variable [Fintype ι]

theorem mono (h : Balanced r V m ε) (he : ε ≤ ε') : Balanced r V m ε' where
  nonneg := h.nonneg
  total := h.total.trans he
  error s := (h.error s).trans he

theorem fee_nonneg (h : Balanced r V m ε) : 0 ≤ ε := (abs_nonneg _).trans h.total

theorem detect (h : Balanced r V m ε) : r ⊤ - 2 * ε ≤ r (univ.sup V) := by
  linarith only [(abs_le.mp h.total).1, (abs_le.mp (h.error univ)).1]

/-- Balance criterion via upper bounds on subsets, detection from all observations
and an upper bound on the total mass. -/
theorem of_upper_bound (hr : IsRank r) {d e t : ℝ}
    (hm : ∀ i, 0 ≤ m i)
    (hdet : r ⊤ - d ≤ r (univ.sup V))
    (hup : ∀ s : Finset ι, r (s.sup V) ≤ ∑ i ∈ s, m i + e)
    (htotal : ∑ i, m i ≤ r ⊤ + t) (ht : 0 ≤ t)
    (he : d + e + t ≤ ε) : Balanced r V m ε := by
  classical
  have he' : 0 ≤ e := by
    simpa only [sup_empty, hr.bot, sum_empty, zero_add] using hup ∅
  have hd : 0 ≤ d := by linarith only [hdet.trans (hr.mono le_top)]
  refine ⟨hm, abs_le.mpr ?_, fun s => abs_le.mpr ?_⟩
  · constructor <;> linarith only [hdet, hup univ, htotal, he', ht, hd, he]
  · have j := hr.sup_le (s.sup V) (sᶜ.sup V)
    rw [← sup_union, union_compl] at j
    constructor
    · linarith only [hdet, j, hup sᶜ, sum_add_sum_compl s m, htotal, he]
    · linarith only [hup s, hd, ht, he]

end Balanced

end full

section group

variable [Fintype ι] (f : ι → κ) (V : ι → L) (m : ι → ℝ)

theorem groupSup_le_iff (j : κ) {x : L} :
    groupSup f V j ≤ x ↔ ∀ i, f i = j → V i ≤ x := by
  simp only [groupSup, Finset.sup_le_iff, mem_filter, mem_univ, true_and]

theorem le_groupSup (i : ι) : V i ≤ groupSup f V (f i) :=
  (groupSup_le_iff _ _ _).mp le_rfl _ rfl

theorem sup_groupSup [DecidableEq κ] (s : Finset κ) :
    s.sup (groupSup f V) = ({i | f i ∈ s} : Finset ι).sup V := by
  apply le_antisymm
  · refine Finset.sup_le fun j hj => (groupSup_le_iff ..).mpr ?_
    rintro i rfl
    exact le_sup (mem_filter.mpr ⟨mem_univ _, hj⟩)
  · exact Finset.sup_le fun i hi =>
      (le_groupSup f V i).trans (le_sup (mem_filter.mp hi).2)

theorem groupSup_apply [DecidableEq κ] (j : κ) :
    groupSup f V j = ({i | f i = j} : Finset ι).sup V := by
  unfold groupSup
  congr

theorem groupSum_apply [DecidableEq κ] (j : κ) :
    groupSum f m j = ∑ i with f i = j, m i := by
  unfold groupSum
  congr

open Classical in
theorem groupSum_eq_sum_subtype (j : κ) [Fintype {i // f i = j}] :
    groupSum f m j = ∑ i : {i // f i = j}, m i :=
  sum_subtype _ (fun x => mem_filter.trans (and_iff_right (mem_univ x))) m

theorem groupSup_eq_sup_subtype (j : κ) [Fintype {i // f i = j}] :
    groupSup f V j = univ.sup fun i : {i // f i = j} => V i :=
  le_antisymm ((groupSup_le_iff ..).mpr fun i hi =>
    le_sup (f := fun i : {i // f i = j} => V i) (mem_univ ⟨i, hi⟩))
    (Finset.sup_le fun i _ => (groupSup_le_iff ..).mp le_rfl _ i.property)

theorem sum_groupSum [DecidableEq κ] (s : Finset κ) :
    ∑ j ∈ s, groupSum f m j = ∑ i with f i ∈ s, m i := by
  simp_rw [groupSum_apply]
  exact sum_fiberwise_eq_sum_filter _ _ _ _

theorem univ_sup_groupSup [Fintype κ] :
    univ.sup (groupSup f V) = univ.sup V := by
  classical
  simp only [sup_groupSup, mem_univ, filter_true]

theorem univ_sum_groupSum [Fintype κ] :
    ∑ j, groupSum f m j = ∑ i, m i := by
  classical
  simp only [sum_groupSum, mem_univ, filter_true]

variable {m V}

theorem Balanced.group [Fintype κ] (h : Balanced r V m ε) :
    Balanced r (groupSup f V) (groupSum f m) ε where
  nonneg _ := sum_nonneg fun i _ => h.nonneg i
  total := by rw [univ_sum_groupSum]; exact h.total
  error s := by classical rw [sup_groupSup, sum_groupSum]; exact h.error _

theorem Capped.group (h : Capped r V m) (hr : IsRank r) :
    Capped r (groupSup f V) (groupSum f m) :=
  fun _ => h.sup_le hr _

variable (V m) {α : Type*}

theorem groupSup_groupSup [Fintype κ] (g : κ → α) :
    groupSup g (groupSup f V) = groupSup (g ∘ f) V := by
  classical
  funext j
  rw [groupSup_apply g, sup_groupSup, groupSup_apply]
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]

theorem groupSum_groupSum [Fintype κ] (g : κ → α) :
    groupSum g (groupSum f m) = groupSum (g ∘ f) m := by
  classical
  funext j
  rw [groupSum_apply g, sum_groupSum, groupSum_apply]
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]

private theorem fiber_symm [DecidableEq κ] (e : κ ≃ ι) (j : κ) :
    ({i | e.symm i = j} : Finset ι) = {e j} := by
  ext; simp only [mem_filter, mem_univ, Equiv.symm_apply_eq, true_and, mem_singleton]

theorem groupSup_symm (e : κ ≃ ι) : groupSup e.symm V = V ∘ e := by
  classical
  funext j
  rw [groupSup_apply, fiber_symm e j, sup_singleton, Function.comp_apply]

theorem groupSum_symm (e : κ ≃ ι) : groupSum e.symm m = m ∘ e := by
  classical
  funext j
  rw [groupSum_apply, fiber_symm e j, sum_singleton, Function.comp_apply]

variable {V m} in
theorem Balanced.reindex [Fintype κ] (h : Balanced r V m ε) (e : κ ≃ ι) :
    Balanced r (V ∘ e) (m ∘ e) ε := by
  rw [← groupSum_symm, ← groupSup_symm]
  exact h.group _

end group

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
