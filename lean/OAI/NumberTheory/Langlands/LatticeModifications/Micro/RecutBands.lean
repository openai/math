module

public import OAI.NumberTheory.Langlands.LatticeModifications.RecutLaw

/-!
# Worker recut bands

Explicit mass lower bounds, from integer translations and truncation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Micro

open Real Finset

variable (m : Micro)

/-- Recuts in a unit bin. -/
def recutBand (i : ℕ) : Finset m.Recut :=
  univ.filter fun j => (i : ℝ) ≤ j.1 ∧ j.1 < i+1

lemma mem_recutBand {i : ℕ} {j : m.Recut} :
    j ∈ m.recutBand i ↔ (i : ℝ) ≤ j.1 ∧ j.1 < i+1 := by
  simp [recutBand]

lemma one_sub_le_recutBand_zero :
    1 - exp (-1/2) ≤ ∑ j ∈ m.recutBand 0, m.prob j.1 := by
  have eq : ∑ j ∈ m.recutBand 0, m.prob j.1 =
      ∑ j ∈ m.recuts with ¬ 1 ≤ j, m.prob j := by
    refine sum_bij' (fun j _ => j.1) (fun j hj => ⟨j,(mem_filter.mp hj).1⟩) ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    · intro j hj
      exact mem_filter.mpr ⟨j.2, not_le.mpr (by simpa using (m.mem_recutBand.mp hj).2)⟩
    · intro j hj
      obtain ⟨hj,h⟩ := mem_filter.mp hj
      simpa [m.mem_recutBand] using And.intro (m.recut_bounds hj).1 (not_le.mp h)
  rw [eq, sub_le_iff_le_add']
  nth_rw 1 [← m.sum_prob]
  rw [← sum_filter_add_sum_filter_not m.recuts (fun j => 1 ≤ j)]
  gcongr
  simpa [recutTail] using m.tail_nat 1

lemma le_recutBand {i : ℕ} (hi : i < m.trunc) :
    exp (-(i:ℝ)-2) ≤ ∑ j ∈ m.recutBand i, m.prob j.1 := by
  have ha : ∀ j ∈ m.recutBand 0, j.1 + i ∈ m.recuts := by
    rintro ⟨j,hj⟩ h
    have hj' : j < 1 := by simpa using (m.mem_recutBand.mp h).2
    obtain ⟨⟨k,t⟩,_,rfl⟩ := mem_image.mp hj
    have hk : k.val = 0 := by
      have h1 : (k.val : ℝ) < 1 :=
        lt_of_le_of_lt (le_add_of_nonneg_left (Int.fract_nonneg _)) hj'
      have : k.val < 1 := by exact_mod_cast h1
      omega
    exact mem_image.mpr ⟨(⟨i,hi⟩,t), mem_univ _, by simp [hk]⟩
  calc
    _ ≤ exp (-(i:ℝ)/2) * exp (-2) := by
      rw [← exp_add, exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    _ ≤ exp (-(i:ℝ)/2) * ∑ j ∈ m.recutBand 0, m.prob j.1 := by
      gcongr
      apply le_trans _ m.one_sub_le_recutBand_zero
      have h1 := add_one_le_exp (1/2)
      have h2 := add_one_le_exp 2
      rw [neg_div, exp_neg, exp_neg]
      field_simp
      nlinarith
    _ ≤ _ := by
      let f : {j // j ∈ m.recutBand 0} → m.Recut :=
        fun j => ⟨_, ha _ j.2⟩
      have hf : Function.Injective f := by
        intro j k e
        exact Subtype.ext (Subtype.ext (add_right_cancel (congrArg (·.1) e)))
      have hs : (m.recutBand 0).attach.image f ⊆ m.recutBand i := by
        intro j hj
        obtain ⟨k,_,rfl⟩ := mem_image.mp hj
        have hk : 0 ≤ k.1.1 ∧ k.1.1 < 1 := by simpa using m.mem_recutBand.mp k.2
        rw [m.mem_recutBand]
        change (i:ℝ) ≤ k.1.1 + i ∧ k.1.1 + i < i+1
        constructor <;> linarith
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (m.prob_pos _).le))
      rw [sum_image hf.injOn, mul_comm, sum_mul, ← sum_attach]
      exact sum_le_sum fun j _ => (m.prob_add j.1.1 i).ge

end OAI.NumberTheory.Langlands.LatticeModifications.Micro
