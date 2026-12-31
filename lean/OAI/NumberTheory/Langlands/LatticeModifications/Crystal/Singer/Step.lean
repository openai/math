module

public import OAI.NumberTheory.Langlands.RankedBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Queue

/-! Charging a rank incrementally. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
open scoped Classical

variable {R : Type*} [Lattice R] [Ranked R]

lemma gap_pair (x y c : R) :
    gap (x ⊔ y) c = gap x (c ⊔ y) + gap y c := by
  rw [gap_eq, gap_eq, gap_eq, sup_assoc, sup_comm c y]; ring

/-- Controlling loss on substituting an overlap z for a floor k.
Compare the reserves gap(z,k) before and gap(z ∨ t,l) after.
Here u is the new tag after v, and t is the total new tag. -/
lemma gap_reserve {k l u v t : R} (h : k ≤ l) (hu : u ≤ t) (hv : v ≤ t) (z : R) :
    gap u (k ⊔ v) ≤
      gap u (z ⊔ v) - (gap (z ⊔ t) l - gap z k) + gap t l := by
  rw [gap_pair z t]
  have e := gap_pair z u (k ⊔ v)
  rw [sup_comm z u, gap_pair, sup_comm (k ⊔ v) z] at e
  have he := gap_anti_right (sup_le (sup_le_sup h hv) (le_sup_of_le_right hu)) z
  have he' := gap_anti_right (sup_le_sup (le_refl z) (show v ≤ k ⊔ v from le_sup_right)) u
  linarith [gap_anti_right (show k ≤ k ⊔ v from le_sup_left) z]

variable [OrderBot R]
variable {α : Type*} [Fintype α] (w : α → ℝ)

def step (c : R) (f : α → R) (a : α) :=
  gap (f a) (c ⊔ (pred w a).sup f)

lemma step_initial {s} (hs : Initial w s) (c : R) (f : α → R) :
    ∑ a ∈ s, step w c f a = gap (s.sup f) c := by
  have h := sum_tel w hs (fun t ↦ gap (t.sup f) c)
  simpa only [Finset.sup_insert, gap_pair, add_sub_cancel_right, Finset.sup_empty,
    gap_eq_zero.mpr (show (⊥ : R) ≤ c from bot_le), sub_zero] using! h

lemma step_total (c : R) (f : α → R) :
    ∑ a, step w c f a = gap (Finset.univ.sup f) c :=
  step_initial w (initial_univ _) c f

lemma step_le (s : Finset α) (c : R) (f : α → R) :
    ∑ a ∈ s, step w c f a ≤ gap (s.sup f) c := by
  let g a := if a ∈ s then f a else ⊥
  have hg (a) : g a ≤ f a := by unfold g; split <;> simp
  calc
    _ ≤ ∑ a ∈ s, step w c g a := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      rw [step, step, show g a = f a by simp [g, ha]]
      exact gap_anti_right (sup_le_sup le_rfl (Finset.sup_mono_fun (fun i _ ↦ hg i))) _
    _ ≤ ∑ a, step w c g a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ gap_nonneg ..
    _ ≤ _ := by
      rw [step_total]
      refine gap_mono_left (Finset.sup_le fun a _ ↦ ?_) _
      unfold g
      split
      · exact Finset.le_sup ‹_›
      · exact bot_le

lemma step_weighted {β : Type*} [Fintype β] (v : β → ℝ) (m : β → α)
    (c : R) (f : α → R) (g : β → R)
    (ht : Finset.univ.sup f = Finset.univ.sup g) (hm : ∀ b, g b ≤ f (m b)) :
    ∑ a, w a * step w c f a ≤ ∑ b, w (m b) * step v c g b := by
  refine weighted_marginal w m _ _ (by rw [step_total, step_total, ht]) fun s hs ↦ ?_
  rw [step_initial w hs]
  apply (step_le v ..).trans
  exact gap_mono_left (Finset.sup_le fun b hb ↦
    (hm b).trans (Finset.le_sup (Finset.mem_filter.mp hb).2)) _

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
