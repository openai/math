module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Integer
public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.FiniteTypes
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.Floor

/-!
# Rational arithmetic, sums and products
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

@[pt_rule] theorem rat_num : CanPT (ApplyP Rat.num) := by
  pt_intro (x,h)
  pt_apply h pt_fst

@[pt_rule] theorem rat_den : CanPT (INPUTP x : ℚ, Bits x.den) := by
  pt_intro (x,h)
  pt_apply h pt_snd

@[pt_rule] theorem rat_mk' :
    CanPT (INPUTP n : ℤ, ALLP d, Bits d ⟶ₚ ALLP (h : _) (h' : _),
      Get (Rat.mk' n d h h')) := by
  pt_intro n d _ _ _
  pt_change Get n ⋏ₚ Bits d
  pt

@[pt_rule] theorem rat_divInt : CanPT (ApplyP₂ Rat.divInt) := by
  pt_intro n d
  pt_split
  · rw [Rat.num_divInt]; pt
  · rw [Rat.den_divInt]; pt

@[pt_rule] theorem rat_mkRat :
    CanPT (INPUTP n : ℤ, ALLP d : ℕ, Bits d ⟶ₚ Get (mkRat n d)) := by
  pt_intro n d _
  rw [Rat.mkRat_eq_divInt]
  pt

@[pt_rule] theorem rat_intCast : CanPT (ApplyP (fun n : ℤ => (n : ℚ))) := by
  pt_intro n
  rw [Rat.intCast_eq_divInt]
  pt

@[pt_rule] theorem rat_ofInt : CanPT (ApplyP Rat.ofInt) := rat_intCast

@[pt_rule] theorem rat_natCast :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ Get (n : ℚ)) := by
  pt_intro n _
  pt_change Get ((n : ℤ) : ℚ)
  pt

@[pt_rule] theorem rat_numLit :
    CanPT (ALLP n : ℕ, Bits n ⟶ₚ Get (OfNat.ofNat n : ℚ)) := rat_natCast

@[pt_rule] theorem rat_neg : CanPT (ApplyP (fun x : ℚ => -x)) := by
  pt_intro x
  rw [Rat.neg_def]; pt

@[pt_rule] theorem rat_inv : CanPT (ApplyP (fun x : ℚ => x⁻¹)) := by
  pt_intro x
  rw [Rat.inv_def]; pt

@[pt_rule] theorem rat_mul : CanPT (ApplyP₂ (fun x y : ℚ => x*y)) := by
  pt_intro x y
  rw [Rat.mul_eq_mkRat]; pt

@[pt_rule] theorem rat_div : CanPT (ApplyP₂ (fun x y : ℚ => x/y)) := by
  pt_intro x y
  rw [div_eq_mul_inv]; pt

@[pt_rule] theorem rat_pow : CanPT (ApplyP₂ (fun (x : ℚ) (n : ℕ) => x^n)) := by
  pt_intro x n
  rw [Rat.pow_eq_mkRat]; pt

@[pt_rule] theorem rat_normalize :
    CanPT (INPUTP n : ℤ, ALLP d : ℕ, Bits d ⟶ₚ ALLP h : d ≠ 0, Get (Rat.normalize n d h)) := by
  pt_intro n d _ h
  rw [Rat.normalize_eq_mkRat]; pt

@[pt_rule] theorem rat_add : CanPT (ApplyP₂ (fun x y : ℚ => x+y)) := by
  pt_intro x y
  rw [Rat.add_def]; pt

@[pt_rule] theorem rat_sub : CanPT (ApplyP₂ (fun x y : ℚ => x-y)) := by
  pt_intro x y
  rw [sub_eq_add_neg]; pt

@[pt_rule] theorem rat_le : CanPT (ApplyP₂ (fun x y : ℚ => x ≤ y)) := by
  pt_intro x y
  rw [← sub_nonneg, ← Rat.num_nonneg]; pt

@[pt_rule] theorem rat_lt : CanPT (ApplyP₂ (fun x y : ℚ => x < y)) := by
  pt_intro x y
  rw [← not_le]; pt

@[pt_rule] theorem rat_eq : CanPT (EqP ℚ) := by
  pt_intro x y
  rw [le_antisymm_iff]; pt

@[pt_rule] theorem rat_max : CanPT (ApplyP₂ (fun x y : ℚ => max x y)) := by
  pt_intro x y
  rw [max_def]; pt

@[pt_rule] theorem rat_min : CanPT (ApplyP₂ (fun x y : ℚ => min x y)) := by
  pt_intro x y
  rw [min_def]; pt

@[pt_rule] theorem rat_abs : CanPT (ApplyP (fun x : ℚ => |x|)) := by
  pt_intro x
  pt_change Get (max x (-x)); pt

@[pt_rule] theorem rat_floor : CanPT (ApplyP (fun x : ℚ => ⌊x⌋)) := by
  pt_intro x
  rw [Rat.floor_def']; pt

@[pt_rule] theorem rat_ceil : CanPT (ApplyP (fun x : ℚ => ⌈x⌉)) := by
  pt_intro x
  rw [Rat.ceil_def']; pt

@[pt_rule] theorem rat_floor' : CanPT (ApplyP Rat.floor) := rat_floor

@[pt_rule] theorem rat_ceil' : CanPT (ApplyP Rat.ceil) := by
  pt (unfoldVal := Rat.ceil)

@[pt_rule] theorem rat_round : CanPT (ApplyP (fun x : ℚ => round x)) := by
  pt_intro x
  rw [round_eq]; pt

@[pt_rule] theorem rat_nfloor : CanPT (INPUTP x : ℚ, Bits ⌊x⌋₊) := by
  pt_intro x
  pt_change Bits ⌊x⌋.toNat; pt

@[pt_rule] theorem rat_nceil : CanPT (INPUTP x : ℚ, Bits ⌈x⌉₊) := by
  pt_intro x
  pt_change Bits ⌈x⌉.toNat; pt

/-! ### Size -/

@[expose] def ratSize (x : ℚ) : ℕ := max x.num.natAbs.size x.den.size

theorem ratSize_num (x : ℚ) : x.num.natAbs.size ≤ ratSize x := le_max_left ..
theorem ratSize_den (x : ℚ) : x.den.size ≤ ratSize x := le_max_right ..

theorem ratSize_normalize (n : ℤ) (d : ℕ) (h) :
    ratSize (Rat.normalize n d h) ≤ max n.natAbs.size d.size := by
  rw [ratSize,Rat.num_normalize,Rat.den_normalize]
  exact max_le_max (Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..))
    (Nat.size_le_size (Nat.div_le_self ..))

theorem ratSize_mul (x y : ℚ) : ratSize (x*y) ≤ ratSize x + ratSize y := by
  rw [Rat.mul_def]
  exact (ratSize_normalize ..).trans (max_le
    ((size_int_mul ..).trans (Nat.add_le_add (ratSize_num _) (ratSize_num _)))
    ((size_mul ..).trans (Nat.add_le_add (ratSize_den _) (ratSize_den _))))

theorem ratSize_add (x y : ℚ) : ratSize (x+y) ≤ ratSize x + ratSize y + 1 := by
  have cross (a b : ℚ) : (a.num*(b.den : ℤ)).natAbs.size ≤ ratSize a + ratSize b := by
    refine (size_int_mul ..).trans (Nat.add_le_add (ratSize_num _) ?_)
    rw [Int.natAbs_natCast]; exact ratSize_den _
  rw [Rat.add_def]
  refine (ratSize_normalize ..).trans (max_le ?_ ?_)
  · refine (Nat.size_le_size (Int.natAbs_add_le ..)).trans ((size_add_max ..).trans ?_)
    exact Nat.add_le_add_right
      (max_le (cross x y) ((cross y x).trans (Nat.add_comm ..).le)) 1
  · exact le_trans ((size_mul ..).trans (Nat.add_le_add (ratSize_den _) (ratSize_den _)))
      (Nat.le_succ _)

@[simp] theorem ratSize_zero : ratSize 0 = 1 := by simp [ratSize]

@[simp] theorem ratSize_one : ratSize 1 = 1 := by simp [ratSize]

@[simp] theorem ratSize_neg (x : ℚ) : ratSize (-x) = ratSize x := by simp [ratSize]

@[simp] theorem ratSize_inv (x : ℚ) : ratSize x⁻¹ = ratSize x := by
  by_cases h : x = 0
  · simp [h]
  have hn := Rat.num_ne_zero.mpr h
  have hs : x.num.sign.natAbs = 1 := by
    rcases lt_or_gt_of_ne hn with h|h
    · rw [Int.sign_eq_neg_one_of_neg h]; rfl
    · rw [Int.sign_eq_one_of_pos h]; rfl
  simp only [ratSize,Rat.num_inv,Rat.den_inv,ite_eq_right hn,Int.natAbs_mul,hs,
    Int.natAbs_natCast,one_mul]
  rw [max_comm]

theorem ratSize_sub (x y : ℚ) : ratSize (x-y) ≤ ratSize x + ratSize y + 1 := by
  simpa [sub_eq_add_neg] using ratSize_add x (-y)

theorem ratSize_div (x y : ℚ) : ratSize (x/y) ≤ ratSize x + ratSize y := by
  simpa [div_eq_mul_inv] using ratSize_mul x y⁻¹

@[pt_rule] theorem rat_size : CanPT (ApplyP ratSize) := by
  pt (unfoldVal := ratSize)

@[pt_rule] theorem short_rat :
    CanPT (ALLP x : ℚ, Little (ratSize x) ⟶ₚ ShortP x) := by
  pt_intro x _
  pt_change ShortTask (Get x.num ⋏ₚ Bits x.den)
  pt_apply short_pack
  · pt_change ShortP x.num
    pt_apply short_int
    pt_apply little_le _ _ pt_arrow (ratSize_num x)
    pt
  · pt_apply short_bits
    pt_apply little_le _ _ pt_arrow (ratSize_den x)
    pt

/-! ### List aggregates -/

universe u v

/-- Bounded growth of accumulator via a subadditive size measure. -/
theorem listAggregatePT :
    CanPT (ALLP (α : Type u) (β : Type v) [PRep α] [PRep β]
        (w : α → ℕ) (s : β → ℕ) (f : List α → β)
        (_ : ∀ x t, s (f (x::t)) ≤ w x + s (f t)),
      ApplyP w ⟶ₚ (ALLP y, Little (s y) ⟶ₚ ShortP y) ⟶ₚ
      Get (f []) ⟶ₚ Little (s (f [])) ⟶ₚ
      (INPUTP x, INPUTP t, Get (f t) ⟶ₚ Get (f (x::t))) ⟶ₚ
      ApplyP f) := by
  pt_intro α β _ _ w s f h _ sh _ _ step l
  have bound (xs : List α) : s (f xs) ≤ (xs.map w).sum + s (f []) := by
    induction xs with
    | nil => simp
    | cons x t ih =>
      rw [List.map_cons,List.sum_cons,Nat.add_assoc]
      exact (h ..).trans (Nat.add_le_add_left ih _)
  pt_apply listIterPT α β f l
  · pt
  · pt
  · pt
  · pt_intro t _
    pt_apply sh
    pt_apply little_le _ _ pt_arrow (bound t)
    pt

@[pt_rule] theorem list_int_sum : CanPT (ApplyP (fun l : List ℤ => l.sum)) := by
  pt_apply listAggregatePT ℤ ℤ (fun x => x.natAbs.size) (fun x => x.natAbs.size) List.sum
    (by intro x t; rw [List.sum_cons]; exact size_int_add ..)
  · pt
  · pt
  · rw [List.sum_nil]; pt
  · rw [List.sum_nil]; pt
  · pt_intro x t _
    rw [List.sum_cons]; pt

@[pt_rule] theorem list_int_prod : CanPT (ApplyP (fun l : List ℤ => l.prod)) := by
  pt_apply listAggregatePT ℤ ℤ (fun x => x.natAbs.size) (fun x => x.natAbs.size) List.prod
    (by intro x t; rw [List.prod_cons]; exact size_int_mul ..)
  · pt
  · pt
  · rw [List.prod_nil]; pt
  · rw [List.prod_nil]; pt
  · pt_intro x t _
    rw [List.prod_cons]; pt

@[pt_rule] theorem list_rat_sum : CanPT (ApplyP (fun l : List ℚ => l.sum)) := by
  pt_apply listAggregatePT ℚ ℚ (fun x => ratSize x + 1) ratSize List.sum
    (by intro x t; rw [List.sum_cons]; exact (ratSize_add x _).trans (by dsimp; omega))
  · pt
  · pt
  · rw [List.sum_nil]; pt
  · rw [List.sum_nil]; pt
  · pt_intro x t _
    rw [List.sum_cons]; pt

@[pt_rule] theorem list_rat_prod : CanPT (ApplyP (fun l : List ℚ => l.prod)) := by
  pt_apply listAggregatePT ℚ ℚ ratSize ratSize List.prod
    (by intro x t; rw [List.prod_cons]; exact ratSize_mul ..)
  · pt
  · pt
  · rw [List.prod_nil]; pt
  · rw [List.prod_nil]; pt
  · pt_intro x t _
    rw [List.prod_cons]; pt

theorem bits_intCast :
    CanPT (ALLP n : ℕ, Get (n : ℤ) ⟶ₚ Bits n) := by
  pt_intro n _
  pt_change Bits ((n : ℤ).natAbs)
  pt

@[pt_rule] theorem bits_list_prod :
    CanPT (INPUTP l : List ℕ, Bits l.prod) := by
  pt_intro l
  pt_apply bits_intCast
  rw [Nat.cast_list_prod]; pt

@[pt_rule] theorem bits_finset_sum :
    CanPT (ALLP (α : Type u) [PRep α], INPUTP s : Finset α, ALLP f : α → ℕ,
      (INPUTP x, ALLP _ : x ∈ s, Bits (f x)) ⟶ₚ Bits (s.sum f)) := by
  pt_intro α _ s f _
  pt_apply bits_intCast
  rw [Nat.cast_sum]; pt

@[pt_rule] theorem bits_finset_prod :
    CanPT (ALLP (α : Type u) [PRep α], INPUTP s : Finset α, ALLP f : α → ℕ,
      (INPUTP x, ALLP _ : x ∈ s, Bits (f x)) ⟶ₚ Bits (s.prod f)) := by
  pt_intro α _ s f _
  pt_apply bits_intCast
  rw [Nat.cast_prod]; pt

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
