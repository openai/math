module

public import OAI.NumberTheory.Langlands.UFrame.Ops

/-!
# Algebraic structures on germs: monoids, groups, rings, fields
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.UFrame

variable {I : Type*} (U : UFrame I) {X : I → Type*}

instance [∀ i, Subsingleton (X i)] : Subsingleton (U.Germ X) where
  allEq _ _ := by ultra with i; exact Subsingleton.elim _ _

instance [∀ i, Nontrivial (X i)] : Nontrivial (U.Germ X) where
  exists_pair_ne := by ultra with i; exact exists_pair_ne (X i)

variable (X)

instance germCommMagma [∀ i, CommMagma (X i)] : CommMagma (U.Germ X) := fast_instance%
  { (inferInstance : Mul (U.Germ X)) with
    mul_comm _ _ := by ultra with i; exact CommMagma.mul_comm _ _ }

instance germSemigroup [∀ i, Semigroup (X i)] : Semigroup (U.Germ X) := fast_instance%
  { (inferInstance : Mul (U.Germ X)) with
    mul_assoc _ _ _ := by ultra with i; exact Semigroup.mul_assoc _ _ _ }

instance germCommSemigroup [∀ i, CommSemigroup (X i)] : CommSemigroup (U.Germ X) := fast_instance%
  { germSemigroup U X, germCommMagma U X with }

instance germMulOne [∀ i, MulOne (X i)] : MulOne (U.Germ X) := fast_instance%
  { (inferInstance : One (U.Germ X)), (inferInstance : Mul (U.Germ X)) with }

instance germMulOneClass [∀ i, MulOneClass (X i)] : MulOneClass (U.Germ X) := fast_instance%
  { germMulOne U X with
    one_mul _ := by ultra with i; exact MulOneClass.one_mul _
    mul_one _ := by ultra with i; exact MulOneClass.mul_one _ }

instance germNPow [∀ i, NPow (X i)] : NPow (U.Germ X) :=
  { npow := fun n x => x ^ n }

instance germMonoid [∀ i, Monoid (X i)] : Monoid (U.Germ X) := fast_instance%
  { germSemigroup U X, germMulOneClass U X, germNPow U X with
    npow_zero _ := by ultra with i; exact Monoid.npow_zero _
    npow_succ _ _ := by ultra with i; exact Monoid.npow_succ _ _ }

instance germCommMonoid [∀ i, CommMonoid (X i)] : CommMonoid (U.Germ X) := fast_instance%
  { germMonoid U X, germCommSemigroup U X with }

instance germZPow [∀ i, ZPow (X i)] : ZPow (U.Germ X) :=
  { zpow := fun n x => x ^ n }

instance germDivInvMonoid [∀ i, DivInvMonoid (X i)] : DivInvMonoid (U.Germ X) := fast_instance%
  { germMonoid U X,
    (inferInstance : Inv (U.Germ X)),
    (inferInstance : Div (U.Germ X)),
    germZPow U X with
    div_eq_mul_inv _ _ := by ultra with i; exact DivInvMonoid.div_eq_mul_inv _ _
    zpow_zero' _ := by ultra with i; exact DivInvMonoid.zpow_zero' _
    zpow_succ' _ _ := by ultra with i; exact DivInvMonoid.zpow_succ' _ _
    zpow_neg' _ _ := by ultra with i; exact DivInvMonoid.zpow_neg' _ _ }

instance germGroup [∀ i, Group (X i)] : Group (U.Germ X) := fast_instance%
  { germDivInvMonoid U X with
    inv_mul_cancel _ := by ultra with i; exact Group.inv_mul_cancel _ }

instance germCommGroup [∀ i, CommGroup (X i)] : CommGroup (U.Germ X) := fast_instance%
  { germGroup U X, germCommMonoid U X with }

instance germAddCommMagma [∀ i, AddCommMagma (X i)] : AddCommMagma (U.Germ X) := fast_instance%
  { (inferInstance : Add (U.Germ X)) with
    add_comm _ _ := by ultra with i; exact AddCommMagma.add_comm _ _ }

instance germAddSemigroup [∀ i, AddSemigroup (X i)] : AddSemigroup (U.Germ X) := fast_instance%
  { (inferInstance : Add (U.Germ X)) with
    add_assoc _ _ _ := by ultra with i; exact AddSemigroup.add_assoc _ _ _ }

instance germAddCommSemigroup [∀ i, AddCommSemigroup (X i)] :
    AddCommSemigroup (U.Germ X) := fast_instance%
  { germAddSemigroup U X, germAddCommMagma U X with }

instance germAddZero [∀ i, AddZero (X i)] : AddZero (U.Germ X) := fast_instance%
  { (inferInstance : Zero (U.Germ X)), (inferInstance : Add (U.Germ X)) with }

instance germAddZeroClass [∀ i, AddZeroClass (X i)] : AddZeroClass (U.Germ X) := fast_instance%
  { germAddZero U X with
    zero_add _ := by ultra with i; exact AddZeroClass.zero_add _
    add_zero _ := by ultra with i; exact AddZeroClass.add_zero _ }

instance germNSMul [∀ i, NSMul (X i)] : NSMul (U.Germ X) :=
  { nsmul := (· • ·) }

instance germAddMonoid [∀ i, AddMonoid (X i)] : AddMonoid (U.Germ X) := fast_instance%
  { germAddSemigroup U X, germAddZeroClass U X, germNSMul U X with
    nsmul_zero _ := by ultra with i; exact AddMonoid.nsmul_zero _
    nsmul_succ _ _ := by ultra with i; exact AddMonoid.nsmul_succ _ _ }

instance germAddCommMonoid [∀ i, AddCommMonoid (X i)] : AddCommMonoid (U.Germ X) := fast_instance%
  { germAddMonoid U X, germAddCommSemigroup U X with }

instance germZSMul [∀ i, ZSMul (X i)] : ZSMul (U.Germ X) :=
  { zsmul := (· • ·) }

instance germSubNegMonoid [∀ i, SubNegMonoid (X i)] : SubNegMonoid (U.Germ X) := fast_instance%
  { germAddMonoid U X,
    (inferInstance : Neg (U.Germ X)),
    (inferInstance : Sub (U.Germ X)),
    germZSMul U X with
    sub_eq_add_neg _ _ := by ultra with i; exact SubNegMonoid.sub_eq_add_neg _ _
    zsmul_zero' _ := by ultra with i; exact SubNegMonoid.zsmul_zero' _
    zsmul_succ' _ _ := by ultra with i; exact SubNegMonoid.zsmul_succ' _ _
    zsmul_neg' _ _ := by ultra with i; exact SubNegMonoid.zsmul_neg' _ _ }

instance germAddGroup [∀ i, AddGroup (X i)] : AddGroup (U.Germ X) := fast_instance%
  { germSubNegMonoid U X with
    neg_add_cancel _ := by ultra with i; exact AddGroup.neg_add_cancel _ }

instance germAddCommGroup [∀ i, AddCommGroup (X i)] : AddCommGroup (U.Germ X) := fast_instance%
  { germAddGroup U X, germAddCommMonoid U X with }

instance germMulZeroClass [∀ i, MulZeroClass (X i)] : MulZeroClass (U.Germ X) := fast_instance%
  { (inferInstance : Mul (U.Germ X)), (inferInstance : Zero (U.Germ X)) with
    zero_mul _ := by ultra with i; exact MulZeroClass.zero_mul _
    mul_zero _ := by ultra with i; exact MulZeroClass.mul_zero _ }

instance germMulZeroOneClass [∀ i, MulZeroOneClass (X i)] :
    MulZeroOneClass (U.Germ X) := fast_instance%
  { germMulOneClass U X, germMulZeroClass U X with }

instance germSemigroupWithZero [∀ i, SemigroupWithZero (X i)] :
    SemigroupWithZero (U.Germ X) := fast_instance%
  { germSemigroup U X, germMulZeroClass U X with }

instance germMonoidWithZero [∀ i, MonoidWithZero (X i)] :
    MonoidWithZero (U.Germ X) := fast_instance%
  { germMonoid U X, germMulZeroOneClass U X, germSemigroupWithZero U X with }

instance germCommMonoidWithZero [∀ i, CommMonoidWithZero (X i)] :
    CommMonoidWithZero (U.Germ X) := fast_instance%
  { germCommMonoid U X, germMonoidWithZero U X with }

instance germGroupWithZero [∀ i, GroupWithZero (X i)] : GroupWithZero (U.Germ X) := fast_instance%
  { germMonoidWithZero U X, germDivInvMonoid U X, (inferInstance : Nontrivial (U.Germ X)) with
    inv_zero := by ultra with i; exact GroupWithZero.inv_zero
    mul_inv_cancel _ := by ultra with i; exact GroupWithZero.mul_inv_cancel _ }

instance germCommGroupWithZero [∀ i, CommGroupWithZero (X i)] :
    CommGroupWithZero (U.Germ X) := fast_instance%
  { germCommMonoidWithZero U X, germGroupWithZero U X with }

instance germDistrib [∀ i, Distrib (X i)] : Distrib (U.Germ X) := fast_instance%
  { (inferInstance : Mul (U.Germ X)), (inferInstance : Add (U.Germ X)) with
    left_distrib _ _ _ := by ultra with i; exact Distrib.left_distrib _ _ _
    right_distrib _ _ _ := by ultra with i; exact Distrib.right_distrib _ _ _ }

instance germAddMonoidWithOne [∀ i, AddMonoidWithOne (X i)] :
    AddMonoidWithOne (U.Germ X) := fast_instance%
  { (inferInstance : NatCast (U.Germ X)), germAddMonoid U X, (inferInstance : One (U.Germ X)) with
    natCast_zero := by ultra with i; exact AddMonoidWithOne.natCast_zero
    natCast_succ _ := by ultra with i; exact AddMonoidWithOne.natCast_succ _ }

instance germAddCommMonoidWithOne [∀ i, AddCommMonoidWithOne (X i)] :
    AddCommMonoidWithOne (U.Germ X) := fast_instance%
  { germAddMonoidWithOne U X, germAddCommMonoid U X with }

instance germAddGroupWithOne [∀ i, AddGroupWithOne (X i)] :
    AddGroupWithOne (U.Germ X) := fast_instance%
  { (inferInstance : IntCast (U.Germ X)), germAddMonoidWithOne U X, germAddGroup U X with
    intCast_ofNat _ := by ultra with i; exact AddGroupWithOne.intCast_ofNat _
    intCast_negSucc _ := by ultra with i; exact AddGroupWithOne.intCast_negSucc _ }

instance germAddCommGroupWithOne [∀ i, AddCommGroupWithOne (X i)] :
    AddCommGroupWithOne (U.Germ X) := fast_instance%
  { germAddCommGroup U X, germAddGroupWithOne U X, germAddCommMonoidWithOne U X with }

instance germNonUnitalNonAssocSemiring [∀ i, NonUnitalNonAssocSemiring (X i)] :
    NonUnitalNonAssocSemiring (U.Germ X) := fast_instance%
  { germAddCommMonoid U X, germDistrib U X, germMulZeroClass U X with }

instance germNonUnitalSemiring [∀ i, NonUnitalSemiring (X i)] :
    NonUnitalSemiring (U.Germ X) := fast_instance%
  { germNonUnitalNonAssocSemiring U X, germSemigroupWithZero U X with }

instance germNonAssocSemiring [∀ i, NonAssocSemiring (X i)] :
    NonAssocSemiring (U.Germ X) := fast_instance%
  { germNonUnitalNonAssocSemiring U X, germMulZeroOneClass U X, germAddCommMonoidWithOne U X with }

instance germSemiring [∀ i, Semiring (X i)] : Semiring (U.Germ X) := fast_instance%
  { germAddCommMonoid U X,
    germMonoidWithZero U X,
    germNonUnitalSemiring U X,
    germNonAssocSemiring U X with }

instance germNonUnitalNonAssocRing [∀ i, NonUnitalNonAssocRing (X i)] :
    NonUnitalNonAssocRing (U.Germ X) := fast_instance%
  { germAddCommGroup U X, germNonUnitalNonAssocSemiring U X with }

instance germNonUnitalRing [∀ i, NonUnitalRing (X i)] : NonUnitalRing (U.Germ X) := fast_instance%
  { germNonUnitalNonAssocRing U X, germNonUnitalSemiring U X with }

instance germNonAssocRing [∀ i, NonAssocRing (X i)] : NonAssocRing (U.Germ X) := fast_instance%
  { germNonUnitalNonAssocRing U X, germNonAssocSemiring U X, germAddCommGroupWithOne U X with }

instance germRing [∀ i, Ring (X i)] : Ring (U.Germ X) := fast_instance%
  { germSemiring U X, germAddCommGroup U X, germAddGroupWithOne U X with }

instance germNonUnitalNonAssocCommSemiring [∀ i, NonUnitalNonAssocCommSemiring (X i)] :
    NonUnitalNonAssocCommSemiring (U.Germ X) := fast_instance%
  { germNonUnitalNonAssocSemiring U X, germCommMagma U X with }

instance germNonUnitalCommSemiring [∀ i, NonUnitalCommSemiring (X i)] :
    NonUnitalCommSemiring (U.Germ X) := fast_instance%
  { germNonUnitalSemiring U X, germCommSemigroup U X with }

instance germNonAssocCommSemiring [∀ i, NonAssocCommSemiring (X i)] :
    NonAssocCommSemiring (U.Germ X) := fast_instance%
  { germNonAssocSemiring U X, germNonUnitalNonAssocCommSemiring U X with }

instance germCommSemiring [∀ i, CommSemiring (X i)] : CommSemiring (U.Germ X) := fast_instance%
  { germSemiring U X, germCommMonoid U X with }

instance germNonUnitalNonAssocCommRing [∀ i, NonUnitalNonAssocCommRing (X i)] :
    NonUnitalNonAssocCommRing (U.Germ X) := fast_instance%
  { germNonUnitalNonAssocRing U X, germNonUnitalNonAssocCommSemiring U X with }

instance germNonUnitalCommRing [∀ i, NonUnitalCommRing (X i)] :
    NonUnitalCommRing (U.Germ X) := fast_instance%
  { germNonUnitalRing U X, germNonUnitalNonAssocCommRing U X with }

instance germNonAssocCommRing [∀ i, NonAssocCommRing (X i)] :
    NonAssocCommRing (U.Germ X) := fast_instance%
  { germNonAssocRing U X, germNonUnitalNonAssocCommRing U X, germNonAssocCommSemiring U X with }

instance germCommRing [∀ i, CommRing (X i)] : CommRing (U.Germ X) := fast_instance%
  { germRing U X, germCommMonoid U X with }

instance germDivisionSemiring [∀ i, DivisionSemiring (X i)] :
    DivisionSemiring (U.Germ X) := fast_instance%
  { germSemiring U X, germGroupWithZero U X, (inferInstance : NNRatCast (U.Germ X)) with
    nnratCast_def _ := by ultra with i; exact DivisionSemiring.nnratCast_def _
    nnqsmul := (· • ·)
    nnqsmul_def _ _ := by ultra with i; exact DivisionSemiring.nnqsmul_def _ _ }

instance germDivisionRing [∀ i, DivisionRing (X i)] : DivisionRing (U.Germ X) := fast_instance%
  { germRing U X,
    germDivInvMonoid U X,
    (inferInstance : Nontrivial (U.Germ X)),
    (inferInstance : NNRatCast (U.Germ X)),
    (inferInstance : RatCast (U.Germ X)) with
    mul_inv_cancel _ := by ultra with i; exact DivisionRing.mul_inv_cancel _
    inv_zero := by ultra with i; exact DivisionRing.inv_zero
    nnratCast_def _ := by ultra with i; exact DivisionRing.nnratCast_def _
    nnqsmul := (· • ·)
    nnqsmul_def _ _ := by ultra with i; exact DivisionRing.nnqsmul_def _ _
    ratCast_def _ := by ultra with i; exact DivisionRing.ratCast_def _
    qsmul := (· • ·)
    qsmul_def _ _ := by ultra with i; exact DivisionRing.qsmul_def _ _ }

instance germSemifield [∀ i, Semifield (X i)] : Semifield (U.Germ X) := fast_instance%
  { germCommSemiring U X, germDivisionSemiring U X, germCommGroupWithZero U X with }

instance germField [∀ i, Field (X i)] : Field (U.Germ X) := fast_instance%
  { germCommRing U X, germDivisionRing U X with }

instance [∀ i, AddMonoidWithOne (X i)] [∀ i, CharZero (X i)] : CharZero (U.Germ X) where
  cast_injective _ _ h := by
    ultra at h
    obtain ⟨i, h⟩ := h.exists
    exact CharZero.cast_injective h

instance [∀ i, Mul (X i)] [∀ i, Zero (X i)] [∀ i, NoZeroDivisors (X i)] :
    NoZeroDivisors (U.Germ X) where
  eq_zero_or_eq_zero_of_mul_eq_zero {_ _} := by
    ultra with i
    exact NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero

instance [∀ i, Mul (X i)] [∀ i, Zero (X i)] [∀ i, IsCancelMulZero (X i)] :
    IsCancelMulZero (U.Germ X) where
  mul_left_cancel_of_ne_zero h := by
    intro b c
    ultra [h] with i hi e
    exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero hi e
  mul_right_cancel_of_ne_zero h := by
    intro b c
    ultra [h] with i hi e
    exact IsRightCancelMulZero.mul_right_cancel_of_ne_zero hi e

instance [∀ i, Semiring (X i)] [∀ i, IsDomain (X i)] : IsDomain (U.Germ X) where

end OAI.NumberTheory.Langlands.UFrame
