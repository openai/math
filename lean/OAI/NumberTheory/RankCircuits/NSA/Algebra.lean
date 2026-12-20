module
public import OAI.NumberTheory.RankCircuits.NSA.Legal
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter


/-!
# Hyper arithmetic
-/

scoped notation "ℚˢ" => fixed Rat

variable {α : Type u}

instance [Zero α] : Zero (Hy α) := ⟨std 0⟩
instance [One α] : One (Hy α) := ⟨std 1⟩
instance [Add α] : Add (Hy α) := ⟨fun x y => ★(x+y)⟩
instance [Sub α] : Sub (Hy α) := ⟨fun x y => ★(x-y)⟩
instance [Mul α] : Mul (Hy α) := ⟨fun x y => ★(x*y)⟩
instance [Div α] : Div (Hy α) := ⟨fun x y => ★(x/y)⟩
instance [Mod α] : Mod (Hy α) := ⟨fun x y => ★(x%y)⟩
instance [Neg α] : Neg (Hy α) := ⟨fun x => ★(-x)⟩
instance [Inv α] : Inv (Hy α) := ⟨fun x => ★(x⁻¹)⟩
instance [LE α] : LE (Hy α) := ⟨fun x y => ★(x ≤ y)⟩
instance [LT α] : LT (Hy α) := ⟨fun x y => ★(x < y)⟩
instance [Min α] : Min (Hy α) := ⟨fun x y => ★(min x y)⟩
instance [Max α] : Max (Hy α) := ⟨fun x y => ★(max x y)⟩

instance [NatCast α] : NatCast (Hy α) := ⟨fun n => std (n : α)⟩
instance [IntCast α] : IntCast (Hy α) := ⟨fun n => std (n : α)⟩
instance [RatCast α] : RatCast (Hy α) := ⟨fun n => std (n : α)⟩
instance [NNRatCast α] : NNRatCast (Hy α) := ⟨fun n => std (n : α)⟩

instance [NSMul α] : NSMul (Hy α) := ⟨fun n x => ★(n • x)⟩
instance [ZSMul α] : ZSMul (Hy α) := ⟨fun n x => ★(n • x)⟩
instance [NPow α] : NPow (Hy α) := ⟨fun n x => ★(x^n)⟩
instance [ZPow α] : ZPow (Hy α) := ⟨fun n x => ★(x^n)⟩

instance [AddMonoid α] : AddMonoid (Hy α) where
  add_assoc := by standardize; exact add_assoc
  zero_add := by standardize; exact zero_add
  add_zero := by standardize; exact add_zero
  nsmul := NSMul.nsmul
  nsmul_zero := by standardize; exact AddMonoid.nsmul_zero
  nsmul_succ := by intro n; standardize; exact AddMonoid.nsmul_succ n

instance [AddCommMonoid α] : AddCommMonoid (Hy α) where
  add_comm := by standardize; exact add_comm

instance [AddGroup α] : AddGroup (Hy α) where
  sub := (· - ·)
  zsmul := ZSMul.zsmul
  sub_eq_add_neg := by standardize; exact sub_eq_add_neg
  zsmul_zero' := by standardize; exact SubNegMonoid.zsmul_zero'
  zsmul_succ' := by intro n; standardize; exact SubNegMonoid.zsmul_succ' n
  zsmul_neg' := by intro n; standardize; exact SubNegMonoid.zsmul_neg' n
  neg_add_cancel := by standardize; exact AddGroup.neg_add_cancel

instance [AddCommGroup α] : AddCommGroup (Hy α) where
  add_comm := by standardize; exact add_comm

instance [Monoid α] : Monoid (Hy α) where
  mul_assoc := by standardize; exact mul_assoc
  one_mul := by standardize; exact one_mul
  mul_one := by standardize; exact mul_one
  npow := NPow.npow
  npow_zero := by standardize; exact Monoid.npow_zero
  npow_succ := by intro n; standardize; exact Monoid.npow_succ n

instance [CommMonoid α] : CommMonoid (Hy α) where
  mul_comm := by standardize; exact mul_comm

instance [AddMonoidWithOne α] : AddMonoidWithOne (Hy α) where
  natCast := Nat.cast
  natCast_zero := by standardize; exact AddMonoidWithOne.natCast_zero
  natCast_succ := by intro n; standardize; exact AddMonoidWithOne.natCast_succ n

instance [AddGroupWithOne α] : AddGroupWithOne (Hy α) where
  intCast := Int.cast
  intCast_ofNat := by intro n; standardize; exact AddGroupWithOne.intCast_ofNat n
  intCast_negSucc := by intro n; standardize; exact AddGroupWithOne.intCast_negSucc n

instance [MonoidWithZero α] : MonoidWithZero (Hy α) where
  zero_mul := by standardize; exact zero_mul
  mul_zero := by standardize; exact mul_zero

instance [CommMonoidWithZero α] : CommMonoidWithZero (Hy α) where
  mul_comm := by standardize; exact mul_comm

instance [Semiring α] : Semiring (Hy α) where
  left_distrib := by standardize; exact Distrib.left_distrib
  right_distrib := by standardize; exact Distrib.right_distrib

instance [CommSemiring α] : CommSemiring (Hy α) where
  mul_comm := by standardize; exact mul_comm

instance [Ring α] : Ring (Hy α) :=
  { (inferInstance : Semiring (Hy α)), (inferInstance : AddGroupWithOne (Hy α)) with }

instance [CommRing α] : CommRing (Hy α) where
  mul_comm := by standardize; exact mul_comm

instance [DivInvMonoid α] : DivInvMonoid (Hy α) where
  div := (· / ·)
  div_eq_mul_inv := by standardize; exact DivInvMonoid.div_eq_mul_inv
  zpow := ZPow.zpow
  zpow_zero' := by standardize; exact DivInvMonoid.zpow_zero'
  zpow_succ' := by intro n; standardize; exact DivInvMonoid.zpow_succ' n
  zpow_neg' := by intro n; standardize; exact DivInvMonoid.zpow_neg' n

instance [Group α] : Group (Hy α) where
  inv_mul_cancel := by standardize; exact Group.inv_mul_cancel

instance [CommGroup α] : CommGroup (Hy α) where
  mul_comm := by standardize; exact mul_comm

instance [Nontrivial α] : Nontrivial (Hy α) where
  exists_pair_ne := by standardize; exact Nontrivial.exists_pair_ne

instance [DivisionRing α] : DivisionRing (Hy α) where
  mul_inv_cancel := by standardize; exact DivisionRing.mul_inv_cancel
  inv_zero := by standardize; exact DivisionRing.inv_zero
  nnratCast := NNRat.cast
  ratCast := Rat.cast
  nnratCast_def := by intro n; standardize; exact DivisionRing.nnratCast_def n
  ratCast_def := by intro n; standardize; exact DivisionRing.ratCast_def n
  nnqsmul q x := ★(q • x)
  qsmul q x := ★(q • x)
  nnqsmul_def := by intro n; standardize; exact DivisionRing.nnqsmul_def n
  qsmul_def := by intro n; standardize; exact DivisionRing.qsmul_def n

instance [Field α] : Field (Hy α) :=
  { (inferInstance : DivisionRing (Hy α)), (inferInstance : CommRing (Hy α)) with }

instance [Preorder α] : Preorder (Hy α) where
  le_refl := by standardize; exact Preorder.le_refl
  le_trans := by standardize; exact Preorder.le_trans
  lt := (· < ·)
  lt_iff_le_not_ge := by standardize; exact Preorder.lt_iff_le_not_ge

instance [PartialOrder α] : PartialOrder (Hy α) where
  le_antisymm := by standardize; exact PartialOrder.le_antisymm

instance [LinearOrder α] : LinearOrder (Hy α) where
  le_total := by standardize; exact LinearOrder.le_total
  min := Min.min
  max := Max.max
  toDecidableLE := fun _ _ => Classical.propDecidable _
  min_def := by
    standardize
    intro a b
    rw [LinearOrder.min_def]
    congr
  max_def := by
    standardize
    intro a b
    rw [LinearOrder.max_def]
    congr

instance [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α] : IsOrderedAddMonoid (Hy α) where
  add_le_add_left := by standardize; exact IsOrderedAddMonoid.add_le_add_left

instance [AddCommMonoid α] [PartialOrder α] [IsOrderedCancelAddMonoid α] : IsOrderedCancelAddMonoid (Hy α) where
  le_of_add_le_add_left := by standardize; exact IsOrderedCancelAddMonoid.le_of_add_le_add_left

instance [Zero α] [One α] [LE α] [ZeroLEOneClass α] : ZeroLEOneClass (Hy α) where
  zero_le_one := by standardize; exact ZeroLEOneClass.zero_le_one

instance [Semiring α] [PartialOrder α] [IsStrictOrderedRing α] : IsStrictOrderedRing (Hy α) where
  mul_lt_mul_of_pos_left := by standardize; exact PosMulStrictMono.mul_lt_mul_of_pos_left
  mul_lt_mul_of_pos_right := by standardize; exact MulPosStrictMono.mul_lt_mul_of_pos_right

instance [Add α] [LE α] [ExistsAddOfLE α] : ExistsAddOfLE (Hy α) where
  exists_add_of_le := by standardize; exact ExistsAddOfLE.exists_add_of_le

instance [Add α] [LE α] [CanonicallyOrderedAdd α] : CanonicallyOrderedAdd (Hy α) where
  le_add_self := by standardize; exact CanonicallyOrderedAdd.le_add_self
  le_self_add := by standardize; exact CanonicallyOrderedAdd.le_self_add

instance [Add α] [LE α] [Sub α] [OrderedSub α] : OrderedSub (Hy α) where
  tsub_le_iff_right := by standardize; exact OrderedSub.tsub_le_iff_right

instance [Mul α] [Zero α] [NoZeroDivisors α] : NoZeroDivisors (Hy α) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by standardize; exact NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero

@[internal_eq]
theorem internal_abs [LinearOrder α] [AddGroup α] (x : Hy α) :
    |x| = ★(|x|) := by
  unfold abs
  standardize
  rfl

@[legal]
theorem legal_abs [LinearOrder α] [AddGroup α] :
    Legal (abs : Hy α → _) := by unfold abs; legal

@[internal_eq]
theorem internal_dvd [Monoid α] (x y : Hy α) :
    (x ∣ y) = ★(x ∣ y) := by
  apply propext
  standardize
  rfl

instance {β : Type v} [Pow α β] : Pow (Hy α) (Hy β) := ⟨fun x y => ★(x ^ y)⟩

@[simp] theorem std_inj {x y : α} : std x = std y ↔ x = y := by
  change _ ↔ Transfer.Use _
  standardize
  rfl

theorem std_injective : Function.Injective (@std α) := fun _ _ => std_inj.mp

@[simp] theorem std_le [LE α] {x y : α} : std x ≤ std y ↔ x ≤ y := by
  change _ ↔ Transfer.Use _
  standardize
  rfl

@[simp] theorem std_lt [LT α] {x y : α} : std x < std y ↔ x < y := by
  change _ ↔ Transfer.Use _
  standardize
  rfl

theorem std_strictMono [Preorder α] : StrictMono (@std α) := fun _ _ => std_lt.mpr

instance [AddMonoidWithOne α] [CharZero α] : CharZero (Hy α) where
  cast_injective := std_injective.comp (Nat.cast_injective (R:=α))

@[simp] theorem std_zero [Zero α] : std (0:α) = 0 := rfl
@[simp] theorem std_one [One α] : std (1:α) = 1 := rfl
@[simp] theorem std_natCast [NatCast α] (n : ℕ) : std (n:α) = n := rfl
@[simp] theorem std_intCast [IntCast α] (n : ℤ) : std (n:α) = n := rfl
@[simp] theorem std_ofNat [NatCast α] (n : ℕ) [n.AtLeastTwo] : std (ofNat(n):α) = ofNat(n) := rfl

theorem std_add [Add α] (x y : α) :
    std (x+y) = std x+std y := by standardize; rfl
theorem std_sub [Sub α] (x y : α) :
    std (x-y) = std x-std y := by standardize; rfl
theorem std_mul [Mul α] (x y : α) :
    std (x*y) = std x*std y := by standardize; rfl
theorem std_div [Div α] (x y : α) :
    std (x/y) = std x/std y := by standardize; rfl
theorem std_neg [Neg α] (x : α) :
    std (-x) = -std x := by standardize; rfl
theorem std_inv [Inv α] (x : α) :
    std (x⁻¹) = (std x)⁻¹ := by standardize; rfl
theorem std_pow [NPow α] (x : α) (n : ℕ) :
    std (x^n) = std x^n := by standardize; rfl
theorem std_zpow [ZPow α] (x : α) (n : ℤ) :
    std (x^n) = std x^n := by standardize; rfl
theorem std_abs [LinearOrder α] [AddGroup α] (x : α) :
    std (|x|) = |std x| := by standardize; rfl

abbrev stdRingHom (α : Type u) [Semiring α] : α →+* Hy α where
  toFun := std
  map_zero' := rfl
  map_one' := rfl
  map_add' := std_add
  map_mul' := std_mul

@[simp] theorem stdRingHom_apply [Semiring α] (x : α) : stdRingHom _ x = std x := rfl

@[coe, internal] def hnatCast [NatCast α] (x : ℕˢ) : Hy α := ★(↑x)
instance [NatCast α] : CoeHTCT ℕˢ (Hy α) := ⟨hnatCast⟩

@[coe, internal] def hintCast [IntCast α] (x : ℤˢ) : Hy α := ★(↑x)
instance [IntCast α] : CoeHTCT ℤˢ (Hy α) := ⟨hintCast⟩

@[coe, internal] def hratCast [RatCast α] (x : ℚˢ) : Hy α := ★(↑x)
instance [RatCast α] : CoeHTCT ℚˢ (Hy α) := ⟨hratCast⟩

end OAI.NumberTheory.RankCircuits.NSA
