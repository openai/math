module

public import OAI.NumberTheory.Langlands.UFrame.Ring
public import Mathlib.Algebra.Algebra.Basic

/-!
# Module structures on germs

Germs of modules are modules over germs, or over standard scalars. We do not register an
instance of algebra over germs: in the self-action case, `algebraMap` would not be defeq
the identity.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.UFrame

variable {I : Type*} (U : UFrame I) {X : I → Type*}

section
variable {R : I → Type*}

instance [∀ i, Semigroup (R i)] [∀ i, SemigroupAction (R i) (X i)] :
    SemigroupAction (U.Germ R) (U.Germ X) where
  toSMul := inferInstance
  mul_smul _ _ _ := by ultra with i; exact mul_smul _ _ _

instance [∀ i, Monoid (R i)] [∀ i, MulAction (R i) (X i)] :
    MulAction (U.Germ R) (U.Germ X) where
  toSemigroupAction := inferInstance
  one_smul _ := by ultra with i; exact one_smul _ _

instance [∀ i, Monoid (R i)] [∀ i, AddMonoid (X i)] [∀ i, DistribMulAction (R i) (X i)] :
    DistribMulAction (U.Germ R) (U.Germ X) where
  toMulAction := inferInstance
  smul_zero _ := by ultra with i; exact smul_zero _
  smul_add _ _ _ := by ultra with i; exact smul_add _ _ _

instance [∀ i, Semiring (R i)] [∀ i, AddCommMonoid (X i)] [∀ i, Module (R i) (X i)] :
    Module (U.Germ R) (U.Germ X) where
  toDistribMulAction := inferInstance
  add_smul _ _ _ := by ultra with i; exact add_smul _ _ _
  zero_smul _ := by ultra with i; exact zero_smul _ _

end

section
variable {R : Type*} [StdScalar R]

instance [Semigroup R] [∀ i, SemigroupAction R (X i)] :
    SemigroupAction R (U.Germ X) where
  toSMul := inferInstance
  mul_smul _ _ _ := by ultra with i; exact mul_smul _ _ _

instance [Monoid R] [∀ i, MulAction R (X i)] :
    MulAction R (U.Germ X) where
  toSemigroupAction := inferInstance
  one_smul _ := by ultra with i; exact one_smul _ _

instance [Monoid R] [∀ i, AddMonoid (X i)] [∀ i, DistribMulAction R (X i)] :
    DistribMulAction R (U.Germ X) where
  toMulAction := inferInstance
  smul_zero _ := by ultra with i; exact smul_zero _
  smul_add _ _ _ := by ultra with i; exact smul_add _ _ _

instance [Semiring R] [∀ i, AddCommMonoid (X i)] [∀ i, Module R (X i)] :
    Module R (U.Germ X) where
  toDistribMulAction := inferInstance
  add_smul _ _ _ := by ultra with i; exact add_smul _ _ _
  zero_smul _ := by ultra with i; exact zero_smul _ _

end

/-- The standard embedding as a ring homomorphism. -/
def stdHom {R : Type*} [NonAssocSemiring R] : R →+* U.H R where
  toFun := U.std
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp]
lemma stdHom_apply {R : Type*} [NonAssocSemiring R] (r : R) :
    U.stdHom r = U.std r := rfl

@[ultra_rule]
lemma cls_stdHom {R : Type*} [NonAssocSemiring R] (r : R) :
    U.stdHom r = U.cls fun _ => r := rfl

end OAI.NumberTheory.Langlands.UFrame
