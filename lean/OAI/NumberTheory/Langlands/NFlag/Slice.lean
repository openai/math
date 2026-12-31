module

public import OAI.NumberTheory.Langlands.NFlag.Cell

/-! # Sliced traces -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag

open Finset

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  {n : ℕ} (F G : NFlag n L) {x y : L}

@[simp] theorem slice_bot : F.slice ⊥ = 0 := by simp [slice]

theorem slice_mono : Monotone F.slice :=
  fun _ _ h => sum_le_sum fun _ _ => mass_mono (inf_le_inf le_rfl h)

theorem slice_inc_inf_mono {a b : L} (h : b ≤ a) (hxy : x ≤ y) :
    F.slice (a ⊓ x) - F.slice (b ⊓ x) ≤ F.slice (a ⊓ y) - F.slice (b ⊓ y) := by
  simp only [slice, ← sum_sub_distrib, ← inf_assoc]
  exact sum_le_sum fun _ _ => mass_inc_inf_mono (inf_le_inf le_rfl h) hxy

theorem slice_inc_inf_le (hxy : x ≤ y) (z : L) :
    F.slice (y ⊓ z) - F.slice (x ⊓ z) ≤ F.slice y - F.slice x := by
  simpa using F.slice_inc_inf_mono hxy (le_top (a := z))

theorem slice_super (x y : L) :
    F.slice x + F.slice y ≤ F.slice (x ⊓ y) + F.slice (x ⊔ y) := by
  have h := F.slice_inc_inf_le (le_sup_left (a := x) (b := y)) y
  rw [inf_eq_right.mpr le_sup_right] at h
  linarith only [h]

/-- Shifting a tail. -/
theorem sum_shift_le (f g : ℕ → ℝ) (m k : ℕ) (M : ℝ)
    (h : ∀ i, f (i+k) ≤ g i) (hf0 : ∀ i, 0 ≤ f i) (hf : ∀ i, f i ≤ M) :
    ∑ i ∈ range m, f i ≤ k * M + ∑ i ∈ range m, g i := by
  calc
    _ ≤ ∑ i ∈ range (k+m), f i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left ..))
        (fun _ _ _ => hf0 _)
    _ ≤ _ := by
      rw [sum_range_add]
      apply add_le_add
      · simpa using sum_le_sum (s := range k) (fun i _ => hf i)
      · exact sum_le_sum fun i _ => by rw [add_comm]; exact h i

theorem slice_inc_le (hxy : x ≤ y) (k : ℕ) (h : ∀ i, F.ge (i+k) ≤ G.ge i) :
    F.slice y - F.slice x ≤ k * (mass y - mass x) + (G.slice y - G.slice x) := by
  simp only [slice, ← sum_sub_distrib, inf_comm _ y, inf_comm _ x]
  apply sum_shift_le
  · intro i
    rw [show i+k+1 = i+1+k by omega]
    exact mass_inc_inf_mono hxy (h _)
  · exact fun _ => sub_nonneg.mpr (mass_mono (inf_le_inf hxy le_rfl))
  · intro i
    simpa using mass_inc_inf_mono hxy (le_top (a := F.ge (i+1)))

end OAI.NumberTheory.Langlands.NFlag

