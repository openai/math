module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Credit

/-! Cells that achieve high weight on any paid slow charge, while having
small expected weight. Error bounds are chosen relative to a uniform
positive lower bound on weight. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Cells
open scoped Classical

variable {S α : Type} [Fintype S] [Fintype α]

structure Good (c : Cells S α) (d : ℕ) (η m M : ℝ) : Prop where
  total : ∑ a, c.mass d a = 1
  lower (a) : m ≤ c.w a
  upper (a) : c.w a ≤ M
  mean : ∑ a, c.w a * c.mass d a ≤ 1 + η * m
  paid {y Y} : c.Pays d y Y → (∀ a, 0 ≤ Y a) →
    1 - y - η * m ≤ ∑ a, c.w a * Y a

variable {c : Cells S α} {d : ℕ} {y : ℝ} {Y : α → ℝ}

lemma Pays.paid (hp : c.Pays d y Y)
    (hy : ∀ a, 0 ≤ Y a) (hw : ∀ a, 0 ≤ c.w a)
    (b : α) (hb : ∀ a, c.w a ≤ c.w b →
      (∀ k, 0 < c.s a k) ∧ c.w a = weight d (c.s a)) :
    decay (c.s b) - y ≤ ∑ a, c.w a * Y a := by
  obtain ⟨t, r, hfull, htv, hbelow, hrv, h⟩ := hp
  have fee : decay (c.s b) - y ≤ r.price {c.s b} := by
    have hr := hbelow.2 {c.s b} 0
    unfold Tune.raise at hr
    have hr' : r.volume ≤ r.price {0, c.s b} := r.mono (by simp)
    have ht' : t.price {0, c.s b} ≤ t.volume := t.prunes (by simp [c.s_nonneg])
    rw [hfull _ (c.s_nonneg _), htv, one_mul] at hr
    linarith
  let B : Finset α := {a | c.w a ≤ c.w b}
  calc
    _ ≤ r.price {c.s b} := fee
    _ ≤ r.price (B.image c.s) := r.mono (by simp [B]; exact ⟨b, le_rfl, rfl⟩)
    _ = ∑ a ∈ B, r.raise (c.before a) (c.s a) := by
      simpa only [Finset.image_insert, Finset.image_empty, r.empty, sub_zero] using!
        (sum_tel c.w (initial_le _ (c.w b)) (fun s ↦ r.price (s.image c.s))).symm
    _ ≤ ∑ a ∈ B, c.w a * Y a := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      obtain ⟨ha', hw'⟩ := hb a (Finset.mem_filter.mp ha).2
      rw [hw']
      exact h a ha'
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun a _ _ ↦ mul_nonneg (hw a) (hy a)

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Cells
