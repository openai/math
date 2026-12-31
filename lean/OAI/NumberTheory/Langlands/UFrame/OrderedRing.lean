module

public import OAI.NumberTheory.Langlands.UFrame.Ring
public import OAI.NumberTheory.Langlands.UFrame.Order
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Sub.Defs

/-!
# Germs respect ordered algebra
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.UFrame

variable {I : Type*} (U : UFrame I) {X : I → Type*} {α : Type*}

@[ultra_rule]
lemma cls_abs [∀ i, Lattice (X i)] [∀ i, AddGroup (X i)] (x : ∀ i, X i) :
    |U.cls x| = U.cls fun i => |x i| := rfl

@[simp]
lemma std_abs [Lattice α] [AddGroup α] (a : α) : U.std |a| = |U.std a| := rfl

instance [∀ i, Zero (X i)] [∀ i, One (X i)] [∀ i, LE (X i)] [∀ i, ZeroLEOneClass (X i)] :
    ZeroLEOneClass (U.Germ X) where
  zero_le_one := by ultra with i; exact zero_le_one

section
variable [∀ i, AddCommMonoid (X i)] [∀ i, Preorder (X i)]

instance [∀ i, IsOrderedAddMonoid (X i)] : IsOrderedAddMonoid (U.Germ X) where
  add_le_add_left := by ultra with i; exact IsOrderedAddMonoid.add_le_add_left

instance [∀ i, IsOrderedCancelAddMonoid (X i)] : IsOrderedCancelAddMonoid (U.Germ X) where
  le_of_add_le_add_left := by
    ultra with i
    exact IsOrderedCancelAddMonoid.le_of_add_le_add_left

end

section
variable [∀ i, Mul (X i)] [∀ i, Zero (X i)] [∀ i, Preorder (X i)]

instance [∀ i, PosMulMono (X i)] : PosMulMono (U.Germ X) where
  mul_le_mul_of_nonneg_left := by
    ultra with i
    exact PosMulMono.mul_le_mul_of_nonneg_left

instance [∀ i, PosMulStrictMono (X i)] : PosMulStrictMono (U.Germ X) where
  mul_lt_mul_of_pos_left := by
    ultra with i
    exact PosMulStrictMono.mul_lt_mul_of_pos_left

instance [∀ i, MulPosMono (X i)] : MulPosMono (U.Germ X) where
  mul_le_mul_of_nonneg_right := by
    ultra with i
    exact MulPosMono.mul_le_mul_of_nonneg_right

instance [∀ i, MulPosStrictMono (X i)] : MulPosStrictMono (U.Germ X) where
  mul_lt_mul_of_pos_right := by
    ultra with i
    exact MulPosStrictMono.mul_lt_mul_of_pos_right

end

instance [∀ i, Semiring (X i)] [∀ i, PartialOrder (X i)] [∀ i, IsOrderedRing (X i)] :
    IsOrderedRing (U.Germ X) where

instance [∀ i, Semiring (X i)] [∀ i, PartialOrder (X i)] [∀ i, IsStrictOrderedRing (X i)] :
    IsStrictOrderedRing (U.Germ X) where

section
variable [∀ i, Add (X i)] [∀ i, LE (X i)]

instance [∀ i, ExistsAddOfLE (X i)] : ExistsAddOfLE (U.Germ X) where
  exists_add_of_le {x _} := by
    have : ∀ i, Nonempty (X i) := fun i => ⟨x.rep i⟩
    ultra with i
    exact exists_add_of_le

instance [∀ i, CanonicallyOrderedAdd (X i)] : CanonicallyOrderedAdd (U.Germ X) where
  le_add_self _ _ := by ultra with i; exact CanonicallyOrderedAdd.le_add_self _ _
  le_self_add _ _ := by ultra with i; exact CanonicallyOrderedAdd.le_self_add _ _


instance [∀ i, Sub (X i)] [∀ i, OrderedSub (X i)] : OrderedSub (U.Germ X) where
  tsub_le_iff_right _ _ _ := by ultra with i; exact OrderedSub.tsub_le_iff_right _ _ _

end

end OAI.NumberTheory.Langlands.UFrame
