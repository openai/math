module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Rational
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Modular arithmetic

Modulus normally needed in binary; enumeration if unary.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

theorem zmod_get_cast {n : ℕ} (x : ZMod n) :
    Get x = Get (x.cast : ℤ) := by
  change Get (zrepr n x) = _
  cases n with
  | zero => rfl
  | succ n => rw [ZMod.cast_eq_val]; rfl

theorem zmod_natAbs_cast {n : ℕ} (x : ZMod n) : (x.cast : ℤ).natAbs = x.val := by
  cases n with
  | zero => rfl
  | succ n => rw [ZMod.cast_eq_val,Int.natAbs_natCast]

@[pt_rule] theorem zmod_castInt :
    CanPT (ALLP n, ApplyP (fun x : ZMod n => (x.cast : ℤ))) := by
  pt_intro n x
  rw [← zmod_get_cast]; pt

@[pt_rule] theorem bits_zmod_val :
    CanPT (ALLP n, INPUTP x : ZMod n, Bits x.val) := by
  pt_intro n x
  rw [← zmod_natAbs_cast]; pt

@[pt_rule] theorem zmod_val :
    CanPT (ALLP (n : ℕ) [NeZero n], Little n ⟶ₚ ApplyP (@ZMod.val n)) := by
  pt_intro n _ _ x
  pt_apply nat_of_bits_le _ n (ZMod.val_lt x).le <;> pt

@[pt_rule] theorem zmod_eq : CanPT (ALLP n, EqP (ZMod n)) := by
  pt_intro n x y
  have h : Function.Injective (fun x : ZMod n => (x.cast : ℤ)) :=
    Function.LeftInverse.injective ZMod.intCast_zmod_cast
  rw [← h.eq_iff]
  pt

@[pt_rule low] theorem zmod_short_val :
    CanPT (ALLP (n : ℕ) (x : ZMod n), Little x.val.size ⟶ₚ ShortP x) := by
  pt_intro n x _
  unfold ShortP
  rw [zmod_get_cast]
  pt_change ShortP (x.cast : ℤ)
  pt_apply short_int
  rw [zmod_natAbs_cast]
  pt

@[pt_rule] theorem zmod_short :
    CanPT (ALLP (n : ℕ) [NeZero n] (x : ZMod n), Little n.size ⟶ₚ ShortP x) := by
  pt_intro n _ x _
  pt_apply zmod_short_val
  pt_apply little_size_le _ n (ZMod.val_lt x).le
  pt

@[pt_rule] theorem zmod_intCast :
    CanPT (ALLP n, Bits n ⟶ₚ ApplyP (fun a : ℤ => (a : ZMod n))) := by
  pt_intro n _ a
  rw [zmod_get_cast,ZMod.coe_intCast]; pt

@[pt_rule] theorem zmod_natCast :
    CanPT (ALLP n k, Bits n ⟶ₚ Bits k ⟶ₚ Get (k : ZMod n)) := by
  pt_intro n k _ _
  rw [←Int.cast_natCast]; pt

@[pt_rule] theorem zmod_zero :
    CanPT (ALLP n, Get (0 : ZMod n)) := by
  pt_intro n
  rw [zmod_get_cast,← Int.cast_zero, ZMod.coe_intCast, Int.zero_emod]
  pt

@[pt_rule] theorem zmod_one :
    CanPT (ALLP n, Bits n ⟶ₚ Get (1 : ZMod n)) := by
  pt_intro n _
  rw [← Nat.cast_one]; pt

@[pt_rule] theorem zmod_num :
    CanPT (ALLP (n k : ℕ) [k.AtLeastTwo],
      Bits n ⟶ₚ Bits k ⟶ₚ Get (OfNat.ofNat k : ZMod n)) := by
  pt_intro n k _ _ _
  pt_change Get (k : ZMod n)
  pt

@[pt_rule] theorem zmod_enum :
    CanPT (INPUTP n : ℕ, ALLP [NeZero n], EnumP (ZMod n)) := by
  pt_intro n _
  pt_apply enumListPT _ ((List.range n).map fun i : ℕ => (i : ZMod n))
    (fun x => List.mem_map.mpr ⟨x.val, List.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩)
  · pt
  · pt

@[pt_rule] theorem zmod_neg :
    CanPT (ALLP n, Bits n ⟶ₚ ApplyP (fun x : ZMod n => -x)) := by
  pt_intro n _ x
  rw [zmod_get_cast,ZMod.intCast_cast_neg]; pt

@[pt_rule] theorem zmod_add :
    CanPT (ALLP n, Bits n ⟶ₚ ApplyP₂ (fun x y : ZMod n => x + y)) := by
  pt_intro n _ x y
  rw [zmod_get_cast,ZMod.intCast_cast_add]; pt

@[pt_rule] theorem zmod_sub :
    CanPT (ALLP n, Bits n ⟶ₚ ApplyP₂ (fun x y : ZMod n => x - y)) := by
  pt_intro n _ x y
  rw [zmod_get_cast,ZMod.intCast_cast_sub]; pt

@[pt_rule] theorem zmod_mul :
    CanPT (ALLP n, Bits n ⟶ₚ ApplyP₂ (fun x y : ZMod n => x * y)) := by
  pt_intro n _ x y
  rw [zmod_get_cast,ZMod.intCast_cast_mul]; pt

@[pt_rule] theorem zmod_inv :
    CanPT (ALLP n, Bits n ⟶ₚ ApplyP (fun x : ZMod n => x⁻¹)) := by
  pt_intro n _ x
  pt_via ((if n = 0 then (x.cast : ℤ).sign else Nat.gcdA x.val n : ℤ) : ZMod n)
  · pt
  · cases n with
    | zero => rw [ite_eq_left rfl]; rfl
    | succ n => rw [ite_eq_right (Nat.succ_ne_zero _)]; rfl

@[pt_rule] theorem zmod_unit :
    CanPT (ALLP n, Bits n ⟶ₚ ApplyP (fun x : ZMod n => IsUnit x)) := by
  pt_intro n _ x
  pt_via x*x⁻¹ = 1
  · pt
  · exact propext ⟨fun h => ⟨⟨x,x⁻¹,h,(mul_comm ..).trans h⟩,rfl⟩, ZMod.mul_inv_of_unit x⟩

@[pt_rule] theorem zmod_div :
    CanPT (ALLP (p : ℕ) [Fact p.Prime], Bits p ⟶ₚ
      ApplyP₂ (fun x y : ZMod p => x/y)) := by
  pt_intro p _ _ x y
  rw [div_eq_mul_inv]; pt

@[pt_rule] theorem zmod_ratCast :
    CanPT (ALLP (p : ℕ) [Fact p.Prime], Bits p ⟶ₚ
      ApplyP (fun q : ℚ => (q : ZMod p))) := by
  pt_intro p _ _ q
  rw [Rat.cast_def]; pt

@[pt_rule] theorem zmod_valMinAbs :
    CanPT (ALLP n, Bits n ⟶ₚ ApplyP (@ZMod.valMinAbs n)) := by
  pt_intro n _ x
  pt_via if n = 0 then (x.cast : ℤ)
    else if x.val ≤ n/2 then (x.val : ℤ) else x.val - (n : ℤ)
  · pt
  · cases n with
    | zero => rw [ite_eq_left rfl]; rfl
    | succ n => rw [ite_eq_right (Nat.succ_ne_zero _)]; rfl

@[pt_rule] theorem zmod_pow :
    CanPT (ALLP n, Bits n ⟶ₚ ApplyP₂ (fun (x : ZMod n) (k : ℕ) => x^k)) := by
  pt_intro n _ x k
  rw [← ZMod.intCast_zmod_cast x, ← Int.cast_pow]
  pt

@[pt_rule high] theorem zmod_pow_bits :
    CanPT (ALLP (n : ℕ) [NeZero n], Bits n ⟶ₚ INPUTP x : ZMod n,
      ALLP k : ℕ, Bits k ⟶ₚ Get (x^k)) := by
  pt_intro n _ _ x k _
  pt_apply binaryPT k (fun i => Get (x^i))
  · pt
  · rw [pow_zero]; pt
  · pt_intro i _ _ b _
    rw [Nat.bit_val,pow_add,Nat.mul_comm 2 i,pow_mul,pow_two]
    pt
  · pt

@[pt_rule] theorem zmod_zpow :
    CanPT (ALLP (p : ℕ) [Fact p.Prime], Bits p ⟶ₚ
      ApplyP₂ (fun (x : ZMod p) (k : ℤ) => x^k)) := by
  pt_intro p _ _ x k
  pt_destruct! k with [i _] [i _]
  · pt_change Get (x ^ (i : ℤ))
    rw [zpow_natCast]; pt
  · rw [zpow_negSucc]; pt

@[pt_rule] theorem list_zmod_sum :
    CanPT (ALLP n, Bits n ⟶ₚ ApplyP (fun l : List (ZMod n) => l.sum)) := by
  pt_intro n _ l
  pt_via ((l.map (fun x : ZMod n => (x.cast : ℤ))).sum : ZMod n)
  · pt
  · simp only [Int.cast_list_sum, List.map_map, Function.comp_def, ZMod.intCast_zmod_cast,
      List.map_id']

@[pt_rule] theorem list_zmod_prod :
    CanPT (ALLP n, Bits n ⟶ₚ ApplyP (fun l : List (ZMod n) => l.prod)) := by
  pt_intro n _ l
  pt_via ((l.map (fun x : ZMod n => (x.cast : ℤ))).prod : ZMod n)
  · pt
  · simp only [Int.cast_list_prod, List.map_map, Function.comp_def, ZMod.intCast_zmod_cast,
      List.map_id']

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
