module
public import OAI.NumberTheory.RankCircuits.Glaze.Ripple

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open Real Classical
variable {I C J D K : Type*} [Fintype I] [Fintype J] [Fintype D] [RCLike K]
variable (bin : I → J) (label : J → C) (bad : Finset I) (A : Matrix I I K)

lemma bin_rank {ε : ℝ}
    (apx : ∀ j, ∃ (u v : D → I → K),
       ∀ i k, bin i = j → i ∉ bad → label j ≠ label (bin k) →
         ‖A i k - ∑ d, u d i * v d k‖ ≤ exp ε) :
    ∃ B R : Matrix I I K,
      (∀ i k, B i k = 0 ∨ B i k = A i k) ∧
      (∀ i k, label (bin i) ≠ label (bin k) → B i k = 0) ∧
      Noise ε (A-B-R) ∧ R.rank ≤ bad.card + Nat.card J * Nat.card D := by
  choose u v hu using apx
  let B := Matrix.of fun i k => if label (bin i) = label (bin k) then A i k else 0
  let U := Matrix.of fun (i : I) (d : bad ⊕ J × D) =>
    d.elim (fun k : bad => if i = k then 1 else 0)
      (fun c => if bin i = c.1 ∧ i ∉ bad then u c.1 c.2 i else 0)
  let V := Matrix.of fun (d : bad ⊕ J × D) k =>
    d.elim (fun i : bad => (A-B) i k)
      (fun c => if label c.1 = label (bin k) then 0 else v c.1 c.2 k)
  refine ⟨B,U*V, ?_, fun i k h => by simp [B,h], ?_, ?_⟩
  · intro i k; simp only [B,Matrix.of_apply]; split <;> simp
  · intro i k
    rw [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [U,V,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
    rw [Finset.sum_eq_single (bin i) _ (by simp)]
    · by_cases h : i ∈ bad
      · rw [Finset.sum_eq_single (⟨i,h⟩ : bad) _ (by simp)]
        · simp [h,(exp_pos ε).le]
        · intro i' _ hi'
          have w : i ≠ i'.val := fun he => hi' (Subtype.ext he.symm)
          simp [w]
      rw [Finset.sum_eq_zero]
      · by_cases e : label (bin i) = label (bin k)
        · simp [B,e,(exp_pos ε).le]
        simpa [B,h,e] using hu (bin i) i k rfl h e
      · intro i' _
        have w : i ≠ i'.val := by rintro rfl; exact h i'.prop
        simp [w]
    intro j _ hj; simp [hj.symm]
  · simpa [Nat.card_eq_fintype_card] using
      (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width

end OAI.NumberTheory.RankCircuits.Glaze
