module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Fits

/-!
# Branch charges for dynamic powering

A branch keeps some slots in a toggled version and replaces others by
differences. Encode the mask by charging roughly `w` bits at each
replacement and a tiny amount per slot.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Modular.Dynamic

/-- Nonpositive bit weight per slot. -/
def debit (q w : ℝ) (b : Bool) : ℝ := -(2*q) - (if b then w else 0)

variable {m : ℕ}

def cost (q w : ℝ) (a : Fin m → Bool) := ∑ i, debit q w (a i)

private theorem debit_le {q w : ℝ} (hq : (2 : ℝ)^(-w) = q) :
    (∑ b : Bool, (2 : ℝ)^debit q w b) ≤ 1 := by
  have hpos : 0 < q := hq ▸ by positivity
  have hlog : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have he : q+1 ≤ (2 : ℝ)^(2*q) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith
  simp only [Fintype.sum_bool, debit, Bool.false_eq_true, ↓reduceIte, sub_zero]
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num), hq, Real.rpow_neg (by norm_num),
    ← mul_add_one, inv_mul_le_iff₀ (by positivity)]
  linarith

theorem total {q w : ℝ} (hq : (2 : ℝ)^(-w) = q) (m : ℕ) (d : ℝ) :
    Total (fun a : Fin m → Bool => d + cost q w a) d := by
  suffices Total (cost (m := m) q w) 0 by simpa using this.shift d
  unfold Total cost
  simp only [Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Real.rpow_zero]
  rw [← Fintype.prod_sum (fun _ : Fin m => fun b => (2 : ℝ)^debit q w b)]
  simpa using pow_le_one₀ (by positivity) (debit_le hq) (n := m)

theorem partitions (a : Fin m → Bool) (q w : ℝ) :
    ∃ (l s : ℕ) (e : Fin l ⊕ Fin s ≃ Fin m), m = l+s ∧
      (∀ i, a (e (.inl i)) = false) ∧ (∀ i, a (e (.inr i)) = true) ∧
      cost q w a = -(2*q*m + w*s) := by
  let p := fun i => a i = false
  let left := (Fintype.equivFin {i // p i}).symm
  let right := (Fintype.equivFin {i // ¬ p i}).symm
  let e := (Equiv.sumCongr left right).trans (Equiv.sumCompl p)
  have L (i) : a (e (.inl i)) = false := (left i).property
  have R (i) : a (e (.inr i)) = true := by
    have h : a (e (.inr i)) ≠ false := (right i).property
    simpa using h
  have len := Fintype.card_congr e.symm
  simp only [Fintype.card_fin, Fintype.card_sum] at len
  refine ⟨_, _, e, len, L, R, ?_⟩
  rw [cost, ← e.sum_comp, Fintype.sum_sum_type, congrArg (Nat.cast (R := ℝ)) len]
  simp [L, R, debit]; ring

/-- Recursion budget with given slope and offset. -/
def budget (z C : ℝ) (m : ℕ) := z + 10*C*m

variable {C w q T L B : ℝ} {l s : ℕ}

/-- After recursing with l rather than m slots, there's room left to
pay the branch cost and cash in s slots if s isn't too small. -/
theorem cash_bound (z : ℝ) (hw : 1 ≤ w) (hc : w ≤ C)
    (len : m = l+s) (many : q*m ≤ s) (hs : 1 ≤ (s : ℝ)) :
    w*s + (budget z C l + (C*s+C*s)) ≤
      (budget z C m - 1) + -(2*q*m+w*s) := by
  subst m
  unfold budget
  rw [Nat.cast_add] at many ⊢
  have hs0 := hs.trans' zero_le_one
  linarith [mul_le_mul_of_nonneg_right hw hs0, mul_le_mul_of_nonneg_right hc hs0]

/-- If s is too small, can discard the branch at this error budget. -/
theorem discard_bound (hw : 1 ≤ w) (hc : w ≤ C)
    (len : m = l+s) (few : (s : ℝ) ≤ q*m) (hm : T ≤ m) (hm' : 1 ≤ (m : ℝ))
    (hq : q ≤ 1) (hL : 0 ≤ L) (hB : 0 ≤ B) (tiny : (L+B)*q ≤ 1) :
    C + (-L*l + B*s) ≤ (budget (-L*T) C m - 1) + -(2*q*m+w*s) := by
  have len' : (l : ℝ) = m - s := by rw [len, Nat.cast_add, add_sub_cancel_right]
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have mcost : (L+B)*s ≤ m :=
    calc _ ≤ (L+B)*(q*m) := mul_le_mul_of_nonneg_left few (by positivity)
         _ = ((L+B)*q)*m := by ring
         _ ≤ m := mul_le_of_le_one_left hm0 tiny
  have C0 : 0 ≤ C := le_trans zero_le_one (hw.trans hc)
  have ws : w*s ≤ C*m :=
    mul_le_mul hc (by rw [len, Nat.cast_add]; simp) (by positivity) C0
  rw [len', budget]
  linarith [mul_le_mul_of_nonneg_left hm hL, mul_le_mul_of_nonneg_left hm' C0,
    mul_le_mul_of_nonneg_right (hw.trans hc) hm0, mul_le_mul_of_nonneg_right hq hm0]

end OAI.NumberTheory.Langlands.Tensor.Modular.Dynamic
