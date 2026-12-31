module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Square
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Leading
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Lattice.Prod
import Mathlib.Tactic.Linarith

/-!
# Square calculus

Criterion using upper bounds. Transposition and regrouping. Marginals.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Function Finset

variable {L : Type*} [Lattice L] [BoundedOrder L] {r : L → ℝ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem Balanced.sum_abs_sub_le (hr : IsRank r) {V V' : ι → L} {m m' : ι → ℝ} {ε ε' : ℝ}
    (h : Balanced r V m ε) (h' : Balanced r V' m' ε') (hle : ∀ i, V i ≤ V' i) :
    ∑ i, |m i - m' i| ≤ 3 * (ε + ε') := by
  classical
  have up (s : Finset ι) : (∑ i ∈ s, m i) - ∑ i ∈ s, m' i ≤ ε + ε' := by
    have hu := hr.mono (sup_mono_fun (s := s) (fun i _ => hle i))
    linarith only [hu, (abs_le.mp (h.error s)).1, (abs_le.mp (h'.error s)).2]
  rw [show (3 : ℝ) = 1 + 2 by norm_num, add_mul, one_mul]
  apply sum_abs_sub_bound up
  intro s
  linarith only [up sᶜ, (abs_le.mp h.total).1, (abs_le.mp h'.total).2,
    sum_add_sum_compl s m, sum_add_sum_compl s m']

section fst

private theorem fiber_fst [DecidableEq ι] (i : ι) :
    ({p | p.1 = i} : Finset (ι × κ)) = {i} ×ˢ univ := by
  ext; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]

theorem groupSum_fst (w : ι × κ → ℝ) (i : ι) :
    groupSum Prod.fst w i = ∑ j, w (i, j) := by
  classical
  rw [groupSum_apply, fiber_fst (κ := κ) i, sum_product, sum_singleton]

theorem groupSup_fst (E : ι × κ → L) (i : ι) :
    groupSup Prod.fst E i = univ.sup fun j => E (i, j) := by
  classical
  rw [groupSup_apply, fiber_fst (κ := κ) i, sup_product_left, sup_singleton]

end fst

variable {V : ι → L} {U : κ → L} {E : ι → κ → L}
variable {m : ι → ℝ} {n : κ → ℝ} {w : ι → κ → ℝ} {ε ε' : ℝ}

namespace Square

variable (h : Square r V m U n E w ε)
include h

theorem mono (he : ε ≤ ε') : Square r V m U n E w ε' :=
  { h with left := h.left.mono he, right := h.right.mono he, edges := h.edges.mono he }

theorem nonneg (i : ι) (j : κ) : 0 ≤ w i j := h.edges.nonneg (i, j)

theorem transpose : Square r U n V m (swap E) (swap w) ε where
  left := h.right
  right := h.left
  edges := h.edges.reindex (Equiv.prodComm _ _)
  capped i j := h.capped j i
  le_left i j := h.le_right j i
  le_right i j := h.le_left j i

theorem marginal (hr : IsRank r) :
    ∑ i, |(∑ j, w i j) - m i| ≤ 6 * ε := by
  have hle (i : ι) : groupSup Prod.fst (uncurry E) i ≤ V i := by
    rw [groupSup_fst]
    exact Finset.sup_le fun j _ => h.le_left i j
  rw [show 6 * ε = 3 * (ε + ε) by linarith only]
  simpa only [groupSum_fst, uncurry] using
    Balanced.sum_abs_sub_le hr (h.edges.group Prod.fst) h.left hle

variable {α β : Type*} [Fintype α] [Fintype β]

theorem group (hr : IsRank r) (f : ι → α) (g : κ → β) :
    Square r (groupSup f V) (groupSum f m) (groupSup g U) (groupSum g n)
      (curry (groupSup (Prod.map f g) (uncurry E)))
      (curry (groupSum (Prod.map f g) (uncurry w))) ε where
  left := h.left.group f
  right := h.right.group g
  edges := h.edges.group _
  capped i j :=
    have hc : Capped r (uncurry E) (uncurry w) := fun _ => h.capped _ _
    hc.group _ hr (i, j)
  le_left i j := (groupSup_le_iff ..).mpr fun p hp => by
    have : f p.1 = i := congrArg Prod.fst hp
    rw [← this]
    exact (h.le_left _ _).trans (le_groupSup f V _)
  le_right i j := (groupSup_le_iff ..).mpr fun p hp => by
    have : g p.2 = j := congrArg Prod.snd hp
    rw [← this]
    exact (h.le_right _ _).trans (le_groupSup g U _)

theorem group_right (hr : IsRank r) (g : κ → β) :
    Square r V m (groupSup g U) (groupSum g n)
      (fun i => groupSup g (E i)) (fun i => groupSum g (w i)) ε := by
  classical
  have fiber (i : ι) (j : β) :
      ({p | Prod.map id g p = (i, j)} : Finset (ι × κ)) =
        {i} ×ˢ ({p | g p = j} : Finset κ) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, Prod.map_apply, id_eq,
      Prod.mk.injEq, mem_product, mem_singleton]
  have hE : curry (groupSup (Prod.map id g) (uncurry E)) = fun i => groupSup g (E i) := by
    funext i j
    rw [curry, groupSup_apply, fiber i j, sup_product_left, sup_singleton, groupSup_apply]
    rfl
  have hw : curry (groupSum (Prod.map id g) (uncurry w)) = fun i => groupSum g (w i) := by
    funext i j
    rw [curry, groupSum_apply, fiber i j, sum_product, sum_singleton, groupSum_apply]
    rfl
  have hV : groupSup id V = V := groupSup_symm _ (Equiv.refl _)
  have hm : groupSum id m = m := groupSum_symm _ (Equiv.refl _)
  rw [← hE, ← hw, ← hV, ← hm]
  exact h.group hr id g

end Square

/-- Square criterion assuming the marginal families have the correct
total masses. `d` is the price for detection; `e` for excess total
edge weight or excess vertex rank. -/
theorem Square.of_upper_bound (hr : IsRank r) {d e : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ j, 0 ≤ n j)
    (hm' : ∑ i, m i = r ⊤) (hn' : ∑ j, n j = r ⊤)
    (hV : ∀ s : Finset ι, r (s.sup V) ≤ ∑ i ∈ s, m i + e)
    (hU : ∀ s : Finset κ, r (s.sup U) ≤ ∑ j ∈ s, n j + e)
    (hcap : ∀ i j, r (E i j) ≤ w i j)
    (hl : ∀ i j, E i j ≤ V i)
    (hr' : ∀ i j, E i j ≤ U j)
    (hw : ∑ p, uncurry w p ≤ r ⊤ + e)
    (hdet : r ⊤ - d ≤ r (univ.sup (uncurry E)))
    (he : d + e ≤ ε) :
    Square r V m U n E w ε := by
  have he' : d + e + 0 ≤ ε := by rwa [add_zero]
  refine ⟨?_, ?_, ?_, hcap, hl, hr'⟩
  · refine Balanced.of_upper_bound hr hm ?_ hV (by rw [hm', add_zero]) le_rfl he'
    exact hdet.trans (hr.mono (Finset.sup_le fun p _ =>
      (hl p.1 p.2).trans (le_sup (mem_univ _))))
  · refine Balanced.of_upper_bound hr hn ?_ hU (by rw [hn', add_zero]) le_rfl he'
    exact hdet.trans (hr.mono (Finset.sup_le fun p _ =>
      (hr' p.1 p.2).trans (le_sup (mem_univ _))))
  · have hc : Capped r (uncurry E) (uncurry w) := fun p => hcap p.1 p.2
    have he0 : 0 ≤ e := by
      simpa only [sup_empty, hr.bot, sum_empty, zero_add] using hV ∅
    refine Balanced.of_upper_bound hr (e := 0) (hc.nonneg hr)
      hdet ?_ hw he0 (by rwa [add_zero])
    intro s
    rw [add_zero]
    exact hc.sup_le hr s

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
