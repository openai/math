module

public import OAI.NumberTheory.RankCircuits.Grid.Index
public import Mathlib.Algebra.Module.Pi

/-!
# Instances on internal vectors of fixed element type

Transfers to ordinary Pi instances.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

variable {I : Obj} {R : Type*}

instance [Zero R] : Zero (I ⟶ᵢ fixed R) := ⟨★(0)⟩
instance [Add R] : Add (I ⟶ᵢ fixed R) := ⟨fun a b => ★(a+b)⟩
instance [Neg R] : Neg (I ⟶ᵢ fixed R) := ⟨fun a => ★(-a)⟩
instance [Sub R] : Sub (I ⟶ᵢ fixed R) := ⟨fun a b => ★(a-b)⟩

instance [AddCommMonoid R] : AddCommMonoid (I ⟶ᵢ fixed R) where
  add_assoc := by standardize; exact add_assoc
  add_comm := by standardize; exact add_comm
  add_zero := by standardize; exact add_zero
  zero_add := by standardize; exact zero_add
  nsmul k a := ★(k • a)
  nsmul_zero := by standardize; exact zero_nsmul
  nsmul_succ k := by standardize; exact AddMonoid.nsmul_succ k

instance [AddCommGroup R] : AddCommGroup (I ⟶ᵢ fixed R) where
  neg_add_cancel := by standardize; exact neg_add_cancel
  sub := (· - ·)
  sub_eq_add_neg := by standardize; exact sub_eq_add_neg
  zsmul k a := ★(k • a)
  zsmul_zero' := by standardize; exact zero_zsmul
  zsmul_succ' k := by standardize; exact SubNegMonoid.zsmul_succ' k
  zsmul_neg' k := by standardize; exact SubNegMonoid.zsmul_neg' k

variable {A : Type*}

instance [SMul A R] : SMul (Hy A) (I ⟶ᵢ fixed R) := ⟨fun a b => ★(a • b)⟩

instance [Semiring A] [AddCommMonoid R] [Module A R] :
    Module (Hy A) (I ⟶ᵢ fixed R) where
  one_smul := by standardize; exact one_smul _
  mul_smul := by standardize; exact mul_smul
  smul_zero := by standardize; exact smul_zero
  smul_add := by standardize; exact smul_add
  zero_smul := by standardize; exact zero_smul _
  add_smul := by standardize; exact add_smul

instance [One R] : One (I ⟶ᵢ fixed R) := ⟨★(1)⟩
instance [Mul R] : Mul (I ⟶ᵢ fixed R) := ⟨fun a b => ★(a*b)⟩

instance [Semiring R] : Semiring (I ⟶ᵢ fixed R) where
  mul_assoc := by standardize; exact mul_assoc
  one_mul := by standardize; exact one_mul
  mul_one := by standardize; exact mul_one
  left_distrib := by standardize; exact left_distrib
  right_distrib := by standardize; exact right_distrib
  zero_mul := by standardize; exact zero_mul
  mul_zero := by standardize; exact mul_zero
  natCast n := ★(↑n)
  natCast_zero := by standardize; exact Nat.cast_zero
  natCast_succ k := by standardize; exact Nat.cast_succ k
  npow k a := ★(a ^ k)
  npow_zero := by standardize; exact pow_zero
  npow_succ k := by standardize; exact (pow_succ · k)

instance [Ring R] : Ring (I ⟶ᵢ fixed R) where
  intCast k := ★(↑k)
  intCast_ofNat k := by standardize; exact Int.cast_natCast k
  intCast_negSucc k := by standardize; exact AddGroupWithOne.intCast_negSucc k

instance [CommSemiring R] : CommSemiring (I ⟶ᵢ fixed R) where
  mul_comm := by standardize; exact mul_comm

instance [CommRing R] : CommRing (I ⟶ᵢ fixed R) where
  mul_comm := by standardize; exact mul_comm

namespace Arr

@[simp] theorem zero_apply [Zero R] (i : I) : (0 : I ⟶ᵢ fixed R) i = 0 := by standardize; rfl
@[simp] theorem one_apply [One R] (i : I) : (1 : I ⟶ᵢ fixed R) i = 1 := by standardize; rfl
@[simp] theorem add_apply [Add R] (x y : I ⟶ᵢ fixed R) (i : I) :
    (x+y) i = x i + y i := by standardize; rfl
@[simp] theorem mul_apply [Mul R] (x y : I ⟶ᵢ fixed R) (i : I) :
    (x*y) i = x i * y i := by standardize; rfl
@[simp] theorem sub_apply [Sub R] (x y : I ⟶ᵢ fixed R) (i : I) :
    (x-y) i = x i - y i := by standardize; rfl
@[simp] theorem neg_apply [Neg R] (x : I ⟶ᵢ fixed R) (i : I) :
    (-x) i = -x i := by standardize; rfl
theorem smul_apply [Semiring R] (a : Hy R) (x : I ⟶ᵢ fixed R) (i : I) :
    (a • x) i = a * x i := by standardize; rfl

end Arr

end OAI.NumberTheory.RankCircuits.NSA
