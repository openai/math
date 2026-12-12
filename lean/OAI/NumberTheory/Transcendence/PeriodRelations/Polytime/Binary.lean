module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Lists
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Binary arithmetic

`Bits n` as alternative to `Get n` (unary). For variables in data
structures, can also just use ℤ (signed binary).
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

/-! ### Elementary binary -/

@[pt_rule] theorem nat_bits :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ Get n.bits) := by
  pt_intro n _
  pt_change Bits n
  pt

@[pt_rule] theorem bits_zero : CanPT (Bits 0) := by
  pt_change Get (Nat.bits 0)
  rw [Nat.zero_bits]
  pt

@[pt_rule] theorem bits_one : CanPT (Bits 1) := by
  pt_change Get (Nat.bits 1)
  rw [Nat.one_bits]
  pt

@[pt_rule] theorem nat_size :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ Get n.size) := by
  pt_intro n _
  rw [← Nat.size_eq_bits_len]
  pt

@[pt_rule] theorem short_bits :
    CanPT (ALLP n : ℕ, Little n.size ⟶ₚ ShortTask (Bits n)) := by
  pt_intro n _
  pt_change ShortP n.bits
  pt_apply shortList
  · rw [Nat.size_eq_bits_len]; pt
  · pt

theorem little_size_le :
    CanPT (ALLP x y : ℕ, ALLP _ : x ≤ y, Little y.size ⟶ₚ Little x.size) := by
  pt_intro x y h _
  pt_apply little_le _ y.size pt_arrow (Nat.size_le_size h)
  pt

theorem short_bits_le :
    CanPT (ALLP x y : ℕ, ALLP _ : x ≤ y, Little y.size ⟶ₚ ShortTask (Bits x)) := by
  pt_intro x y h _
  pt_apply short_bits
  pt_apply little_size_le _ y h
  pt

private theorem bits_left (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => simp only [Nat.bits_append_bit n b h, List.foldr_cons, ih]

@[pt_rule high] theorem bits_eq :
    CanPT (ALLP x y : ℕ, Bits x ⟶ₚ Bits y ⟶ₚ Get (x = y)) := by
  pt_intro x y _ _
  have : Function.Injective Nat.bits := (Function.LeftInverse.injective
    (g := fun bs : List Bool => bs.foldr Nat.bit 0) bits_left)
  rw [← this.eq_iff]
  pt

@[pt_rule] theorem nat_bodd :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ Get n.bodd) := by
  pt_intro n _
  pt_via n.bits.head?.getD false
  · pt
  · rw [Nat.bodd_eq_bits_head]
    cases n.bits <;> rfl

@[pt_rule] theorem bits_div2 :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ Bits n.div2) := by
  pt_intro n _
  pt_change Get n.div2.bits
  rw [Nat.div2_bits_eq_tail]
  pt

@[pt_rule] theorem bits_bit :
    CanPT (INPUTP b : Bool, ALLP n : ℕ, Bits n ⟶ₚ Bits (Nat.bit b n)) := by
  pt_intro b n _
  pt_cases h : n = 0 ∧ b = false
  · pt
  · rw [h.1, h.2, Nat.bit_false_zero]; pt
  pt_change Get (Nat.bit b n).bits
  rw [Nat.bits_append_bit]
  · pt
  · cases b <;> simp_all

@[pt_rule] theorem bits_dite :
    CanPT (INPUTP p : Prop, ALLP [Decidable p] (x : p → ℕ) (y : ¬p → ℕ),
      (ALLP h, Bits (x h)) ⟶ₚ (ALLP h, Bits (y h)) ⟶ₚ Bits (dite p x y)) := by
  pt_intro p _ _ _ _ _
  pt_cases h : p
  · pt
  · rw [dite_eq_left h]; pt
  · rw [dite_eq_right h]; pt

@[pt_rule] theorem bits_ite :
    CanPT (INPUTP p : Prop, ALLP [Decidable p] (x y : ℕ),
      (ALLP _ : p, Bits x) ⟶ₚ (ALLP _ : ¬p, Bits y) ⟶ₚ Bits (if p then x else y)) := by
  pt_intro p _ _ _ _ _
  pt_cases h : p
  · pt
  · rw [ite_eq_left h]; pt
  · rw [ite_eq_right h]; pt

@[pt_rule] theorem bits_shiftRight :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ INPUTP i : ℕ, Bits (n >>> i)) := by
  pt_intro n _ i
  pt_apply loopPT i (fun j => Bits (n >>> j))
  · pt
  · rw [Nat.shiftRight_zero]; pt
  · pt_intro j _ _
    rw [Nat.shiftRight_succ, ←Nat.div2_val]; pt
  · pt_intro j _
    pt_apply short_bits_le _ n (Nat.shiftRight_le ..)
    pt

@[pt_rule] theorem nat_testBit :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ INPUTP i, Get (n.testBit i)) := by
  pt_intro n _ i
  pt_via (n >>> i).bodd
  · pt
  · rw [Nat.bodd, Nat.testBit_shiftRight]
    simp

@[pt_rule] theorem bits_shiftLeft :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ INPUTP i : ℕ, Bits (n <<< i)) := by
  pt_intro n _ i
  pt_cases h : n = 0
  · pt
  · rw [h,Nat.zero_shiftLeft]; pt
  pt_apply loopPT i (fun j => Bits (n <<< j))
  · pt
  · rw [Nat.shiftLeft_zero]; pt
  · pt_intro j _ _
    have : n <<< (j+1) = Nat.bit false (n <<< j) := by
      simp [Nat.shiftLeft_eq, Nat.bit_val, pow_succ, ← mul_assoc]
      rw [mul_comm,mul_assoc]
    rw [this]; pt
  · pt_intro j _
    pt_apply short_bits
    rw [Nat.size_shiftLeft h]
    pt

/-! ### Binary recursion -/

theorem loopDownPT :
    CanPT (INPUTP n : ℕ, ALLP A : ℕ → PTask wₚ,
      A n ⟶ₚ (INPUTP i, ALLP _ : i < n, A (i+1) ⟶ₚ A i) ⟶ₚ
      (INPUTP i, ALLP _ : i ≤ n, ShortTask (A i)) ⟶ₚ A 0) := by
  pt_intro n A _ step _
  rw [← Nat.sub_self n]
  pt_apply loopPT n (fun j => A (n-j))
  · pt
  · rw [Nat.sub_zero]; pt
  · pt_intro i _ _
    pt_apply step _ (by omega)
    · pt
    · rw [show n - (i+1) + 1 = n - i by omega]
      pt
  · pt_intro i _
    have : n - i ≤ n := by omega
    pt

theorem binaryPT₂ :
    CanPT (ALLP x y : ℕ, Bits x ⟶ₚ Bits y ⟶ₚ ALLP A : ℕ → ℕ → PTask wₚ,
      A 0 0 ⟶ₚ
      (ALLP m n : ℕ, Bits m ⟶ₚ Bits n ⟶ₚ A m n ⟶ₚ
        INPUTP b c : Bool, ALLP (_ : Nat.bit b m ≤ x) (_ : Nat.bit c n ≤ y),
        A (Nat.bit b m) (Nat.bit c n)) ⟶ₚ
      (ALLP (m n : ℕ) (_ : m ≤ x) (_ : n ≤ y), Bits m ⟶ₚ Bits n ⟶ₚ ShortTask (A m n)) ⟶ₚ
      A x y) := by
  pt_intro x y _ _ A _ step short
  rw [← @Nat.shiftRight_zero x, ← @Nat.shiftRight_zero y]
  pt_apply loopDownPT (max x.size y.size) (fun i => A (x >>> i) (y >>> i))
  · pt
  · rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (Nat.size_le.mp (le_max_left ..)),
      Nat.div_eq_of_lt (Nat.size_le.mp (le_max_right ..))]
    pt
  · pt_intro i _ recAlg
    rw [Nat.shiftRight_succ, Nat.shiftRight_succ, ← Nat.div2_val, ← Nat.div2_val] at recAlg
    rw [← Nat.bit_bodd_div2 (x >>> i), ← Nat.bit_bodd_div2 (y >>> i)]
    pt_apply step _ _ _ _
      (by rw [Nat.bit_bodd_div2]; exact Nat.shiftRight_le ..)
      (by rw [Nat.bit_bodd_div2]; exact Nat.shiftRight_le ..) <;> pt
  · pt_intro i _
    pt_apply short _ _ (Nat.shiftRight_le ..) (Nat.shiftRight_le ..) <;> pt

theorem binaryPT :
    CanPT (ALLP x : ℕ, Bits x ⟶ₚ ALLP A : ℕ → PTask wₚ,
      A 0 ⟶ₚ
      (ALLP m : ℕ, Bits m ⟶ₚ A m ⟶ₚ
        INPUTP b : Bool, ALLP _ : Nat.bit b m ≤ x, A (Nat.bit b m)) ⟶ₚ
      (ALLP (m : ℕ) (_ : m ≤ x), Bits m ⟶ₚ ShortTask (A m)) ⟶ₚ
      A x) := by
  pt_intro x _ A _ _ _
  pt_apply binaryPT₂ x x (fun m _ => A m) <;> pt

/-- Recover bits from tests "is it at least k?". Actually enough to test
the next bit during a binary search. -/
theorem recoverBitsQuery :
    CanPT (ALLP n : ℕ, Little n.size ⟶ₚ
      (INPUTP i : ℕ, ALLP (p : ℕ) (_ : p = n >>> (i+1)), Bits p ⟶ₚ
        Get ((Nat.bit true p) <<< i ≤ n)) ⟶ₚ Bits n) := by
  pt_intro n h check
  pt_obtain k hk := h
  rw [← @Nat.shiftRight_zero n]
  pt_apply loopDownPT k (fun i => Bits (n >>> i))
  · pt
  · rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.size_le.mp hk)]
    pt
  · pt_intro i _ _
    let p := n >>> (i+1)
    pt_have := check i p rfl
    · pt
    · pt
    have eq : n >>> i = Nat.bit (decide (Nat.bit true p <<< i ≤ n)) p := by
      have hp : p = (n >>> i) / 2 := Nat.shiftRight_succ ..
      have pow : 0 < 2 ^ i := Nat.two_pow_pos _
      simp only [Nat.shiftLeft_eq, ← Nat.le_div_iff_mul_le pow, ← Nat.shiftRight_eq_div_pow]
      by_cases h' : Nat.bit true p ≤ n >>> i
      · rw [decide_eq_true h', Nat.bit_val]
        rw [Nat.bit_val] at h'
        simp at h' ⊢
        omega
      · rw [decide_eq_false h', Nat.bit_val]
        rw [Nat.bit_val] at h'
        simp at h' ⊢
        omega
    rw [eq]; pt
  · pt_intro i _
    pt_apply short_bits_le _ n (Nat.shiftRight_le ..)
    pt

theorem recoverBits :
    CanPT (ALLP n : ℕ, Little n.size ⟶ₚ
      (ALLP k : ℕ, Bits k ⟶ₚ Get (k ≤ n)) ⟶ₚ Bits n) := by
  pt_intro n _ _
  pt_apply recoverBitsQuery <;> pt

/-! ### Size bounds -/

theorem size_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem size_add_max (x y : ℕ) : (x+y).size ≤ max x.size y.size + 1 := by
  have a := Nat.size_le.mp (le_max_left x.size y.size)
  have b := Nat.size_le.mp (le_max_right x.size y.size)
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

theorem size_add (x y : ℕ) : (x+y).size ≤ x.size + y.size := by
  obtain rfl|hx := Nat.eq_zero_or_pos x
  · simp
  obtain rfl|hy := Nat.eq_zero_or_pos y
  · simp
  refine (size_add_max x y).trans ?_
  have := Nat.size_pos.mpr hx
  have := Nat.size_pos.mpr hy
  omega

theorem size_mul (x y : ℕ) : (x*y).size ≤ x.size + y.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

@[pt_rule] theorem little_size_add :
    CanPT (ALLP x y : ℕ, Little x.size ⟶ₚ Little y.size ⟶ₚ Little (x+y).size) := by
  pt_intro x y _ _
  pt_apply little_le _ _ pt_arrow (size_add x y)
  pt

@[pt_rule] theorem little_size_mul :
    CanPT (ALLP x y : ℕ, Little x.size ⟶ₚ Little y.size ⟶ₚ Little (x*y).size) := by
  pt_intro x y _ _
  pt_apply little_le _ _ pt_arrow (size_mul x y)
  pt

/-! ### Conversion unary -/

@[pt_rule] theorem bits_succ :
    CanPT (ALLP x : ℕ, Bits x ⟶ₚ Bits x.succ) := by
  pt_intro x _
  pt_apply binaryPT x (fun n => Bits n.succ)
  · pt
  · pt_change Bits 1; pt
  · pt_intro n _ _ b _
    have : (Nat.bit b n).succ = Nat.bit (!b) (if b then n.succ else n) := by
      cases b <;> simp [Nat.bit_val]; omega
    rw [this]; pt
  · pt_intro n _ _
    pt_change ShortTask (Bits (n+1))
    pt

@[pt_rule low] theorem bits_nat :
    CanPT (INPUTP n : ℕ, Bits n) := by
  pt_intro n
  pt_apply loopPT n Bits
  · pt
  · pt
  · pt_intro i _ _
    pt_apply bits_succ
    pt
  · pt_intro i _
    pt_apply short_bits
    pt_apply little_le _ _ pt_arrow (size_self i)
    pt

theorem nat_of_bits :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ Little n ⟶ₚ Get n) := by
  pt_intro n _ _
  pt_apply recoverNat <;> pt

theorem nat_of_bits_le :
    CanPT (ALLP (x y : ℕ) (_ : x ≤ y), Bits x ⟶ₚ Little y ⟶ₚ Get x) := by
  pt_intro x y h _ _
  pt_apply nat_of_bits
  · pt
  pt_apply little_le _ y pt_arrow h
  pt

/-! ### Arithmetic -/

@[pt_rule high] theorem bits_le :
    CanPT (ALLP x y : ℕ, Bits x ⟶ₚ Bits y ⟶ₚ Get (x ≤ y)) := by
  pt_intro x y _ _
  pt_apply binaryPT₂ x y (fun m n => Get (m ≤ n))
  · pt
  · pt
  · pt_true; exact le_rfl
  · pt_intro m n _ _ _ b c _ _
    pt_via m ≤ n ∧ (m = n → b → c)
    · pt
    · apply propext
      cases b <;> cases c <;> simp [Nat.bit_val] <;> omega
  · pt

@[pt_rule high] theorem bits_lt :
    CanPT (ALLP x y : ℕ, Bits x ⟶ₚ Bits y ⟶ₚ Get (x < y)) := by
  pt_intro x y _ _
  rw [← not_le]; pt

@[pt_rule] theorem bits_min :
    CanPT (ALLP x y : ℕ, Bits x ⟶ₚ Bits y ⟶ₚ Bits (min x y)) := by
  pt_intro x y _ _
  rw [min_def]; pt

@[pt_rule] theorem bits_max :
    CanPT (ALLP x y : ℕ, Bits x ⟶ₚ Bits y ⟶ₚ Bits (max x y)) := by
  pt_intro x y _ _
  rw [max_def]; pt

@[pt_rule] theorem bits_add :
    CanPT (ALLP x y : ℕ, Bits x ⟶ₚ Bits y ⟶ₚ Bits (x+y)) := by
  pt_intro x y _ _
  pt_apply binaryPT₂ x y (fun m n => Bits (m+n))
  · pt
  · pt
  · pt
  · pt_intro m n _ _ _ b c _ _
    have : Nat.bit b m + Nat.bit c n =
        if c then (Nat.bit b (m+n)).succ else Nat.bit b (m+n) := by
      cases c <;> simp [Nat.bit_val] <;> omega
    rw [this]; pt
  · pt

@[pt_rule] theorem bits_sub :
    CanPT (ALLP x y : ℕ, Bits x ⟶ₚ Bits y ⟶ₚ Bits (x-y)) := by
  pt_intro x y _ _
  pt_apply recoverBits
  · pt_apply little_size_le _ x (Nat.sub_le ..)
    pt
  · pt_intro k _
    pt_via k = 0 ∨ k+y ≤ x
    · pt
    · apply propext; omega

@[pt_rule] theorem bits_pred :
    CanPT (ALLP x : ℕ, Bits x ⟶ₚ Bits x.pred) := by
  pt_intro x _
  rw [Nat.pred_eq_sub_one]; pt

@[pt_rule] theorem bits_mul :
    CanPT (ALLP x y : ℕ, Bits x ⟶ₚ Bits y ⟶ₚ Bits (x*y)) := by
  pt_intro x y _ _
  pt_apply binaryPT y (fun n => Bits (x*n))
  · pt
  · rw [mul_zero]; pt
  · pt_intro n _ _ b _
    have : x * Nat.bit b n = Nat.bit false (x*n) + (if b then x else 0) := by
      rw [Nat.bit_val, Nat.bit_val, mul_add, mul_left_comm]
      cases b <;> simp
    rw [this]; pt
  · pt

@[pt_rule] theorem bits_div :
    CanPT (ALLP x y : ℕ, Bits x ⟶ₚ Bits y ⟶ₚ Bits (x/y)) := by
  pt_intro x y _ _
  pt_apply recoverBits
  · pt_apply little_size_le _ x (Nat.div_le_self ..)
    pt
  · pt_intro k _
    pt_cases h : y = 0
    · pt
    · rw [h,Nat.div_zero]; pt
    · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]
      pt

@[pt_rule] theorem bits_mod :
    CanPT (ALLP x y : ℕ, Bits x ⟶ₚ Bits y ⟶ₚ Bits (x%y)) := by
  pt_intro x y _ _
  rw [Nat.mod_eq_sub_mul_div]; pt

@[pt_rule high] theorem bits_dvd :
    CanPT (ALLP x y : ℕ, Bits x ⟶ₚ Bits y ⟶ₚ Get (x ∣ y)) := by
  pt_intro x y _ _
  rw [Nat.dvd_iff_mod_eq_zero]; pt

theorem size_pow_le (x n : ℕ) : (x^n).size ≤ x.size*n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (size_mul ..).trans (by omega)

@[pt_rule] theorem little_size_pow :
    CanPT (ALLP x n : ℕ, Little x.size ⟶ₚ Little n ⟶ₚ Little (x^n).size) := by
  pt_intro x n _ _
  pt_apply little_le _ _ pt_arrow (size_pow_le x n)
  pt

@[pt_rule] theorem bits_pow :
    CanPT (ALLP x : ℕ, Bits x ⟶ₚ INPUTP n : ℕ, Bits (x^n)) := by
  pt_intro x _ n
  pt_apply loopPT n (fun i => Bits (x^i))
  · pt
  · rw [pow_zero]; pt
  · pt_intro i _ _
    rw [pow_succ]; pt
  · pt

@[pt_rule] theorem bits_sqrt :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ Bits n.sqrt) := by
  pt_intro n _
  pt_apply recoverBits
  · pt_apply little_size_le _ n (Nat.sqrt_le_self _)
    pt
  · pt_intro k _
    rw [Nat.le_sqrt]; pt

@[pt_rule] theorem nat_sqrt : CanPT (ApplyP Nat.sqrt) := by
  pt_intro n
  pt_apply nat_of_bits_le _ n (Nat.sqrt_le_self _) <;> pt

theorem clog_le_size (b x : ℕ) : Nat.clog b x ≤ x.size := by
  rcases le_or_gt b 1 with h|h
  · rw [Nat.clog_of_left_le_one h]; exact Nat.zero_le _
  exact Nat.clog_le_of_le_pow ((Nat.lt_size_self x).le.trans (Nat.pow_le_pow_left h _))

@[pt_rule] theorem nat_clog :
    CanPT (ALLP b x : ℕ, Bits b ⟶ₚ Bits x ⟶ₚ Get (Nat.clog b x)) := by
  pt_intro b x _ _
  pt_cases h : b ≤ 1
  · pt
  · rw [Nat.clog_of_left_le_one h]; pt
  pt_apply recoverNat
  · pt_apply little_le _ _ pt_arrow (clog_le_size b x)
    pt
  · pt_intro i hi
    pt_via Nat.clog b x ≤ i
    · rw [Nat.clog_le_iff_le_pow (Nat.lt_of_not_ge h)]
      pt
    · apply propext; omega

@[pt_rule] theorem nat_log :
    CanPT (ALLP b x : ℕ, Bits b ⟶ₚ Bits x ⟶ₚ Get (Nat.log b x)) := by
  pt_intro b x _ _
  pt_cases h : b ≤ 1
  · pt
  · rw [Nat.log_of_left_le_one h]; pt
  pt_cases hx : x = 0
  · pt
  · rw [hx,Nat.log_zero_right]; pt
  pt_apply recoverNat
  · pt_apply little_le _ _ pt_arrow (Nat.log_le_clog b x)
    pt
  · pt_intro i hi
    pt_via Nat.log b x < i+1
    · rw [Nat.log_lt_iff_lt_pow (Nat.lt_of_not_ge h) hx]; pt
    · apply propext; omega

@[pt_rule] theorem nat_log2 :
    CanPT (ALLP x : ℕ, Bits x ⟶ₚ Get x.log2) := by
  pt_intro x _
  rw [Nat.log2_eq_log_two]; pt

@[pt_rule] theorem bits_factorial :
    CanPT (INPUTP n : ℕ, Bits n.factorial) := by
  pt_intro n
  pt_apply loopPT n (fun i => Bits i.factorial)
  · pt
  · rw [Nat.factorial_zero]; pt
  · pt_intro i _ _
    rw [Nat.factorial_succ]; pt
  · pt_intro i _
    pt_apply short_bits_le _ _ (Nat.factorial_le_pow i); pt

@[pt_rule] theorem bits_descFactorial :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ INPUTP k : ℕ, Bits (n.descFactorial k)) := by
  pt_intro n _ k
  pt_apply loopPT k (fun i => Bits (n.descFactorial i))
  · pt
  · rw [Nat.descFactorial_zero]; pt
  · pt_intro i _ _
    rw [Nat.descFactorial_succ]; pt
  · pt_intro i _
    pt_apply short_bits_le _ _ (Nat.descFactorial_le_pow n i); pt

@[pt_rule] theorem bits_choose :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ INPUTP k : ℕ, Bits (n.choose k)) := by
  pt_intro n _ k
  rw [Nat.choose_eq_descFactorial_div_factorial]; pt

@[pt_rule] theorem nat_even :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ Get (Even n)) := by
  pt_intro n _
  rw [Nat.even_iff]; pt

@[pt_rule] theorem nat_odd :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ Get (Odd n)) := by
  pt_intro n _
  rw [Nat.odd_iff]; pt

@[pt_rule] theorem nat_prime : CanPT (ApplyP Nat.Prime) := by
  pt_intro n
  rw [Nat.prime_def_lt]; pt

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
