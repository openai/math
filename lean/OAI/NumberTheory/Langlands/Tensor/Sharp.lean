module

public import OAI.NumberTheory.Langlands.Tensor.Product
import OAI.NumberTheory.Langlands.Tensor.GaugeBasic

/-!
# Sharp direct-sum formula

Abstract semiring form. A multiplicative price with crude addition rule
and monotonicity under inclusion of summands has the exact soft addition
rule. Raise the sum to powers and group words by counts, to estimate it
within a sublinear error from polynomially many groups. On a single group
there is no error because all terms are the same and we compute the price
exactly on natural numbers.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

/-- Remove an overhead by taking k large. -/
theorem wb_le_of_sq {a b : WithBot ℝ} (c : ℝ)
    (h : ∀ k : ℕ, (k*k) • a ≤ (k*k) • b + ↑(k*c : ℝ)) : a ≤ b := by
  induction a
  · exact bot_le
  rename_i a
  induction b
  · simpa using h 1
  rename_i b
  rw [WithBot.coe_le_coe]
  by_contra! hn
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (c / (a-b)))
  obtain ⟨kp, hc⟩ := max_lt_iff.mp hk
  rw [div_lt_iff₀ (sub_pos.mpr hn)] at hc
  specialize h k
  rw [← WithBot.coe_nsmul, ← WithBot.coe_nsmul, ← WithBot.coe_add,
    WithBot.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul] at h
  linarith [mul_lt_mul_of_pos_left hc kp]

namespace Word

/-- Counts of each letter in a word. -/
abbrev Counts (ι : Type) (n : ℕ) := ι → Fin (n+1)

def counts {ι : Type} {n} (a : Fin n → ι) : Counts ι n :=
  fun i => ⟨Nat.card {j // a j = i}, Nat.lt_succ_iff.mpr ((Nat.card_le_card_of_injective
    _ Subtype.val_injective).trans_eq (Nat.card_fin _))⟩


variable {ι : Type} {n : ℕ}

theorem prod_eq [Fintype ι] {M : Type*} [CommMonoid M] (x : ι → M)
    (a : Fin n → ι) :
    ∏ j, x (a j) = ∏ i, x i ^ (counts a i).val := by
  classical
  rw [← Fintype.prod_fiberwise a]
  apply Finset.prod_congr rfl
  intro i _
  have e : (fun j : {j // a j = i} => x (a j.val)) = fun _ => x i :=
    funext (fun j => congrArg x j.property)
  rw [e]
  simp [counts, Nat.card_eq_fintype_card]

theorem prod_same [Finite ι] {M : Type*} [CommMonoid M] (x : ι → M)
    {a b : Fin n → ι} (h : counts a = counts b) :
    ∏ j, x (a j) = ∏ j, x (b j) := by
  let := Fintype.ofFinite ι
  rw [prod_eq, prod_eq, h]

abbrev Group (c : Counts ι n) := {a // counts a = c}

variable [Finite ι] {w : ℝ}

/-- Soft maximum within one group of words. -/
def weight (w : ℝ) (x : ι → WithBot ℝ) (c : Counts ι n) :=
  soft w (fun a : Group c => ∑ j, x (a.val j))

theorem weight_empty (x : ι → WithBot ℝ) (c : Counts ι n) [IsEmpty (Group c)] :
    weight w x c = ⊥ := soft_empty ..

theorem weight_eq (hw : 0 ≤ w) (x : ι → WithBot ℝ) {c : Counts ι n} (a : Group c) :
    weight w x c = (∑ j, x (a.val j)) + ↑(w * Real.log (Nat.card (Group c))) := by
  let : Nonempty (Group c) := ⟨a⟩
  rw [weight, ← soft_const hw]
  apply congrArg
  funext b
  have := prod_same (fun i => Multiplicative.ofAdd (x i))
    (b.property.trans a.property.symm)
  exact this

theorem soft_weight (hw : 0 ≤ w) (x : ι → WithBot ℝ) (n : ℕ) :
    soft w (fun c : Counts ι n => weight w x c) = n • soft w x := by
  unfold weight
  rw [← soft_group w (fun a : Fin n → ι => ∑ j, x (a j)) counts,
    soft_pi hw (fun _ : Fin n => x)]
  simp

theorem weight_le (hw : 0 ≤ w) (x : ι → WithBot ℝ) (c : Counts ι n) :
    weight w x c ≤ n • soft w x := by
  rw [← soft_weight hw]
  exact le_soft _ _ c

theorem card_counts (ι : Type) [Finite ι] (k : ℕ) :
    Nat.card (Counts ι (k*k)) ≤ 2 ^ (k * (2 * Nat.card ι)) := by
  rw [Nat.card_fun, Nat.card_fin, ← mul_assoc, pow_mul, pow_mul, sq]
  gcongr
  calc
    k*k+1 ≤ (k+1)*(k+1) := by nlinarith
    _ ≤ _ := Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self

theorem soft_le_of_weight (hw : 0 ≤ w) {x : ι → WithBot ℝ} {a : WithBot ℝ}
    (h : ∀ n (c : Counts ι n), weight w x c ≤ n • a) :
    soft w x ≤ a := by
  apply wb_le_of_sq ((2 * Nat.card ι : ℕ) * (w * Real.log 2))
  intro k
  rw [← soft_weight hw]
  refine (soft_le hw (h _)).trans (add_le_add_right (WithBot.coe_le_coe.mpr ?_) _)

  calc
    _ ≤ w * Real.log ((2:ℝ) ^ (k * (2 * Nat.card ι))) := by
      apply mul_le_mul_of_nonneg_left _ hw
      apply Real.log_le_log (by exact_mod_cast Nat.card_pos)
      exact_mod_cast card_counts ι k
    _ = _ := by rw [Real.log_pow, Nat.cast_mul]; ring

end Word
end OAI.NumberTheory.Langlands.Tensor

namespace OAI.NumberTheory.Langlands.Tensor

variable {R : Type*} [CommSemiring R]

structure SemiPrice (p : R → WithBot ℝ) (c : ℝ) : Prop where
  zero : p 0 = ⊥
  one : p 1 = 0
  mul : ∀ x y, p (x*y) = p x + p y
  add : ∀ x y, p (x+y) ≤ max (p x) (p y) + ↑c
  incl : ∀ x y, p x ≤ p (x+y)

namespace SemiPrice

variable {p : R → WithBot ℝ} {c : ℝ} (h : SemiPrice p c)
include h

theorem nat_mono {m n : ℕ} (hmn : m ≤ n) : p m ≤ p n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.cast_add]
  exact h.incl ..

theorem nat_nonneg {m : ℕ} (hm : 0 < m) : 0 ≤ p m := by
  simpa only [Nat.cast_one, h.one] using h.nat_mono (Nat.succ_le_iff.mpr hm)

theorem pow (x : R) (n : ℕ) : p (x^n) = n • p x := by
  induction n with
  | zero => simp [h.one]
  | succ n ih => rw [pow_succ, h.mul, ih, succ_nsmul]

theorem prod {ι : Type*} (s : Finset ι) (f : ι → R) :
    p (∏ i ∈ s, f i) = ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.one]
  | insert a s ha ih => rw [Finset.prod_insert ha, h.mul, ih, Finset.sum_insert ha]

theorem width_nonneg {w : ℝ} (hw : p 2 = ↑(w * Real.log 2)) : 0 ≤ w := by
  apply nonneg_of_mul_nonneg_left _ (Real.log_pos (show (1:ℝ)<2 by norm_num))
  have := h.nat_nonneg (show 0 < (2:ℕ) by decide)
  rw [Nat.cast_ofNat, hw] at this
  exact WithBot.coe_le_coe.mp this

theorem nat {w : ℝ} (hw : p 2 = ↑(w * Real.log 2)) {m : ℕ} (hm : 0 < m) :
    p m = ↑(w * Real.log m) := by
  have he : p m ≠ ⊥ := (lt_of_lt_of_le (WithBot.bot_lt_coe 0) (h.nat_nonneg hm)).ne'
  lift p m to ℝ using he with a ha
  rw [WithBot.coe_eq_coe]
  by_contra ne
  obtain ⟨n,hn⟩ := exists_nat_gt ((w * Real.log 2)/|a - w * Real.log m|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne)), ← abs_of_nonneg
      (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  obtain ⟨k,hl,hr⟩ := exists_nat_pow_near (Nat.one_le_pow n m hm) (show (1:ℕ)<2 by decide)
  have l := h.nat_mono hl
  have r := h.nat_mono hr.le
  simp only [Nat.cast_pow, Nat.cast_ofNat, h.pow, hw, ← ha, ← WithBot.coe_nsmul,
    WithBot.coe_le_coe, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at l r
  have l' := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr hl)) (h.width_nonneg hw)
  have r' := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr hr.le)) (h.width_nonneg hw)
  push_cast at l' r'
  simp only [Real.log_pow, Nat.cast_add, Nat.cast_one] at l' r'
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).not_gt hn


open Word

variable {ι : Type} [Fintype ι]

theorem group {w : ℝ} (hw : p 2 = ↑(w * Real.log 2)) (x : ι → R) {n : ℕ}
    (r : Counts ι n) [Fintype (Word.Group r)] :
    p (∑ a : Word.Group r, ∏ j, x (a.val j)) = weight w (fun i => p (x i)) r := by
  cases isEmpty_or_nonempty (Word.Group r)
  · rw [weight_empty, Fintype.sum_empty, h.zero]
  let a := Classical.arbitrary (Word.Group r)
  have e : (fun b : Word.Group r => ∏ j, x (b.val j)) =
      fun _ => ∏ j, x (a.val j) :=
    funext fun b => prod_same x (b.property.trans a.property.symm)
  rw [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h.mul, h.prod,
    weight_eq (h.width_nonneg hw) _ a, h.nat hw Fintype.card_pos,
    Nat.card_eq_fintype_card, add_comm]

theorem sharp {w : ℝ} (hw : p 2 = ↑(w * Real.log 2)) (x : ι → R) :
    p (∑ i, x i) = soft w (fun i => p (x i)) := by
  classical
  have hw0 := h.width_nonneg hw
  let G (n) (r : Counts ι n) := ∑ a : Word.Group r, ∏ j, x (a.val j)
  have e (n : ℕ) : n • p (∑ i, x i) = p (∑ r, G n r) := by
    rw [← h.pow]
    congr 1
    calc
      _ = ∏ _ : Fin n, ∑ i, x i := by simp
      _ = ∑ a : Fin n → ι, ∏ j, x (a j) := Fintype.prod_sum _
      _ = _ := (Fintype.sum_fiberwise counts _).symm
  apply le_antisymm
  · apply wb_le_of_sq ((2 * Nat.card ι : ℕ) * c)
    intro k
    rw [e, ← mul_assoc, ← Nat.cast_mul]
    apply crude_sum p c h.zero h.add
    · rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact card_counts ..
    · intro r _
      exact (h.group hw x r).trans_le (weight_le hw0 ..)
  · apply soft_le_of_weight hw0
    intro n r
    rw [e, ← h.group hw x r, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    exact h.incl ..

end SemiPrice
end OAI.NumberTheory.Langlands.Tensor
