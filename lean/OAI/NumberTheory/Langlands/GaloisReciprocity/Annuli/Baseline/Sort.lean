module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Baseline.Cost

/-!
# Sorting with common slots

Min-max sort a list of widths together with some slots that are common functions
of the P-score. This shifts a whole list by a variable, at no additional cost.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Baseline

variable {B : Type} {c : ℝ} {μ : B → Measure Scores} {χ : B → ℝ} {b : Width B → ℝ}

/-- Slot k shifted to the right in a seed list. -/
def slide (c a g : ℝ) (r : ℝ → ℕ) (k : ℕ) : Width B :=
  fun i s ↦ seed c (a + (k + (r s.1 : ℝ))*g) i s

variable {r : ℝ → ℕ}

lemma admissible_slide (hc : 0 ≤ c) (hr : Measurable r) (a g : ℝ) (k : ℕ) :
    Admissible c (slide c a g r k : Width B) where
  meas _ := by unfold slide seed; fun_prop
  range _ _ := ⟨le_max_left .., max_le hc (min_le_left ..)⟩
  mono _ _ _ := fun _ _ h ↦ max_le_max le_rfl (min_le_min le_rfl (by gcongr))

variable [Fintype B]

private lemma Laws.slide_step (h : Laws c μ χ b) (hc : 0 ≤ c) (hr : Measurable r)
    (N : ℕ) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    ∑ k ∈ Finset.range N, b (slide c a g r k) ≤
    ∑ k ∈ Finset.range (N+1), b (slide c a g (fun x ↦ (r x).pred) k) := by
  let w (k : ℕ) : Width B := slide c a g (fun x ↦ (r x).pred) k
  have aw (k) : Admissible c (w k) :=
    admissible_slide hc ((measurable_of_countable Nat.pred).comp hr) a g k
  let f x := if r x = 0 then 0 else c
  have mf : Measurable f :=
    Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const measurable_const
  have bf (x) : f x ∈ Set.Icc 0 c := by unfold f; split <;> simp [hc]
  let u : Width B := fun _ s ↦ f s.1
  have au : Admissible c u :=
    ⟨fun _ ↦ mf.comp measurable_fst, fun _ _ ↦ bf _, fun _ _ _ _ _ _ ↦ le_rfl⟩
  have join (k : ℕ) : w k ≤ w (k+1) := by
    intro i s
    unfold w slide seed
    gcongr
    exact Nat.le_succ _
  have rotate (k : ℕ) : (u ⊔ w k) ⊓ w (k+1) = slide c a g r k := by
    funext i s
    change min (max (f s.1) (w k i s)) (w (k+1) i s) = _
    unfold f
    split
    next hs =>
      rw [max_eq_right ((aw k).range i s).1, min_eq_left (join k i s)]
      simp [w, slide, hs]
    next hs =>
      rw [max_eq_left ((aw k).range i s).2, min_eq_right ((aw (k+1)).range i s).2]
      unfold w slide
      have hn : k+1 + (r s.1).pred = k + r s.1 := by rw [Nat.pred_eq_sub_one]; omega
      rw [show ((k+1 : ℕ) : ℝ) + (r s.1).pred = (k : ℝ) + r s.1 by exact_mod_cast hn]
  suffices (∑ k ∈ Finset.range N, b (slide c a g r k)) + b (u ⊔ w N) ≤
      ∑ k ∈ Finset.range (N+1), b (w k) from
    (le_add_of_nonneg_right (h.nonneg_cost hc (au.sup (aw N)))).trans this
  induction N with
  | zero =>
    have hs := h.submodular au (aw 0)
    rw [show b u = 0 from h.common _ mf bf, zero_add] at hs
    simpa using (le_add_of_nonneg_left (h.nonneg_cost hc (au.inf (aw 0)))).trans hs
  | succ N IH =>
    have hs := h.submodular (au.sup (aw N)) (aw (N+1))
    rw [rotate, sup_assoc, sup_eq_right.mpr (join N)] at hs
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (N+1)]
    linarith only [hs, IH]

lemma Laws.slide_le (h : Laws c μ χ b) (hc : 0 ≤ c) (hr : Measurable r)
    (n : ℕ) (hn : ∀ x, r x ≤ n)
    (N : ℕ) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    ∑ k ∈ Finset.range N, b (slide c a g r k) ≤
    ∑ k ∈ Finset.range (N+n), b (seed c (a+k*g)) := by
  induction n generalizing r N with
  | zero =>
    simp only [Nat.le_zero] at hn
    have e (k) : slide c a g r k = (seed c (a+k*g) : Width B) := by
      funext i s
      simp [slide, hn]
    simp [e]
  | succ n IH =>
    rw [show N + n.succ = N+1+n by omega]
    exact (h.slide_step hc hr N a hg).trans
      (IH ((measurable_of_countable Nat.pred).comp hr)
        (fun x ↦ Nat.pred_le_pred (hn x)) (N+1))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Baseline
