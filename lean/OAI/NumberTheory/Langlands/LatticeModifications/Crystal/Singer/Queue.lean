module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Prod.Lex
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-! Ordering finite charges by increasing price. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

open scoped Classical

variable {α : Type*} [Fintype α] (w : α → ℝ)

def key (i : α) : ℝ ×ₗ ℕ :=
  toLex (w i, (Fintype.equivFin α i).val)

/-- Set of strict predecessors. -/
def pred (i : α) : Finset α :=
  {j | key w j < key w i}

/-- Initial segment. -/
def Initial (s : Finset α) : Prop :=
  ∀ i ∈ s, pred w i ⊆ s

theorem key_injective : Function.Injective (key w) := by
  intro i j h
  apply (Fintype.equivFin α).injective
  exact Fin.ext (congrArg (fun x ↦ (ofLex x).2) h)

variable {w}

theorem mem_pred {i j} : i ∈ pred w j ↔ key w i < key w j := by
  simp [pred]

theorem mem_pred_of_lt {i j} (h : w i < w j) : i ∈ pred w j :=
  mem_pred.mpr (Prod.Lex.left _ _ h)

theorem le_of_mem_pred {i j} (h : i ∈ pred w j) : w i ≤ w j := by
  by_contra! h'
  exact (mem_pred.mp h).not_gt (mem_pred.mp (mem_pred_of_lt h'))

variable (w)

@[simp] theorem self_notMem_pred (i) : i ∉ pred w i :=
  fun h ↦ (lt_irrefl _ <| mem_pred.mp h)

theorem initial_pred (i) : Initial w (pred w i) :=
  fun _ hj _ hk ↦ mem_pred.mpr ((mem_pred.mp hk).trans (mem_pred.mp hj))

theorem initial_univ : Initial w Finset.univ :=
  fun _ _ ↦ Finset.subset_univ _

theorem initial_le (x : ℝ) : Initial w {i | w i ≤ x} :=
  fun _ hj _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (le_of_mem_pred hk).trans (Finset.mem_filter.mp hj).2⟩

@[elab_as_elim]
theorem pred_induction [DecidableEq α] {p : Finset α → Prop} (init : p ∅)
    (step : ∀ i, p (pred w i) → p (insert i (pred w i)))
    (s) (hs : Initial w s) : p s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain rfl|hne := s.eq_empty_or_nonempty
    · exact init
    obtain ⟨i,hi,hm⟩ := s.exists_max_image (key w) hne
    have eq : s = insert i (pred w i) := by
      refine Finset.Subset.antisymm ?_ (Finset.insert_subset hi (hs _ hi))
      intro j hj
      rcases (hm j hj).eq_or_lt with h|h
      · rw [key_injective _ h]; exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (mem_pred.mpr h)
    rw [eq]
    exact step i (ih _ ⟨hs _ hi, fun sub ↦ self_notMem_pred _ _ (sub hi)⟩ (initial_pred _ _))

theorem sum_tel [DecidableEq α] {s} (hs : Initial w s) (f : Finset α → ℝ) :
    ∑ i ∈ s, (f (insert i (pred w i)) - f (pred w i)) = f s - f ∅ := by
  refine pred_induction w (by simp) ?_ s hs
  intro i hi
  rw [Finset.sum_insert (self_notMem_pred _ _), hi, sub_add_sub_cancel]

theorem initial_insert [DecidableEq α] (i) : Initial w (insert i (pred w i)) := by
  intro j hj l hl
  apply Finset.mem_insert_of_mem
  rcases Finset.mem_insert.mp hj with rfl|hj
  · exact hl
  · exact initial_pred _ _ _ hj hl

/-- At equal total charge, larger charge on cheap prefixes
implies smaller total price. -/
theorem weighted_marginal [DecidableEq α] {β : Type*} [Fintype β] (m : β → α)
    (p : α → ℝ) (q : β → ℝ) (ht : ∑ i, p i = ∑ j, q j)
    (hs : ∀ s, Initial w s → ∑ j with m j ∈ s, q j ≤ ∑ i ∈ s, p i) :
    ∑ i, w i * p i ≤ ∑ j, w (m j) * q j := by
  let r (i : α) := ∑ j with m j = i, q j
  let f (i : α) := p i - r i
  have pos (s) (hs' : Initial w s) : 0 ≤ ∑ i ∈ s, f i := by
    simp only [f, Finset.sum_sub_distrib, sub_nonneg]
    suffices ∑ i ∈ s, r i = ∑ j with m j ∈ s, q j from
      this.trans_le (hs s hs')
    have : ∀ j ∈ ({j | m j ∈ s} : Finset β), m j ∈ s :=
      fun _ hj ↦ (Finset.mem_filter.mp hj).2
    refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to this q)
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (and_iff_right_of_imp (fun e ↦ e.symm ▸ hi)).symm
  have aux (s) (hs' : Initial w s) :
      ∀ a : ℝ, (∀ i ∈ s, w i ≤ a) → (∑ i ∈ s, w i * f i) ≤ a * ∑ i ∈ s, f i := by
    refine pred_induction w (by simp) ?_ s hs'
    intro j ih a ha
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (ha j (Finset.mem_insert_self ..)) (pos _ (initial_insert _ _)))
    rw [Finset.sum_insert (self_notMem_pred _ _), Finset.sum_insert (self_notMem_pred _ _),
      mul_add]
    exact add_le_add le_rfl (ih _ fun _ hi ↦ le_of_mem_pred hi)

  obtain ⟨a,ha⟩ : ∃ a : ℝ, ∀ i ∈ Finset.univ, w i ≤ a := by
    rcases Finset.univ (α := α) |>.eq_empty_or_nonempty with h|h
    · exact ⟨0, by simp [h]⟩
    obtain ⟨_,_,hi⟩ := Finset.univ.exists_max_image w h
    exact ⟨_,hi⟩
  have h := aux _ (initial_univ w) a ha
  have hr : ∑ i, r i = ∑ j, q j := Finset.sum_fiberwise _ m q
  simp only [f, mul_sub, Finset.sum_sub_distrib] at h
  rw [ht, hr] at h
  apply le_trans (sub_nonpos.mp (show ∑ i, w i * p i - ∑ i, w i * r i ≤ 0 from
    h.trans (by simp)))
  apply le_of_eq
  refine Eq.trans ?_ (Finset.sum_fiberwise _ m _)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold r
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [(Finset.mem_filter.mp hj).2]

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
