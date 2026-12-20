module

public import OAI.NumberTheory.RankCircuits.Grid.Array
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Internal matrices on chosen indices

Entries in standard fixed types at standard level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
open Matrix

universe u v w

@[internal] def HMatrix (I : Obj.{u}) (J : Obj.{v}) (R : Type w) : Obj :=
  ★(Matrix I J R)

namespace HMatrix

variable {I J K : Obj} {R : Type*}

@[internal] def entry (x : HMatrix I J R) (i : I) (j : J) : Hy R := ★(x i j)

instance : CoeFun (HMatrix I J R) (fun _ => I → J → Hy R) := ⟨entry⟩

theorem ext {x y : HMatrix I J R} (h : ∀ i j, x i j = y i j) : x = y := by
  standardize with h
  exact Matrix.ext h

instance [Zero R] : Zero (HMatrix I J R) := ⟨★(0)⟩
instance [Add R] : Add (HMatrix I J R) := ⟨fun a b => ★(a+b)⟩
instance [Neg R] : Neg (HMatrix I J R) := ⟨fun a => ★(-a)⟩
instance [Sub R] : Sub (HMatrix I J R) := ⟨fun a b => ★(a-b)⟩

instance [AddCommMonoid R] : AddCommMonoid (HMatrix I J R) where
  add_assoc := by standardize; exact add_assoc
  add_comm := by standardize; exact add_comm
  add_zero := by standardize; exact add_zero
  zero_add := by standardize; exact zero_add
  nsmul k a := ★(k • a)
  nsmul_zero := by standardize; exact zero_nsmul
  nsmul_succ k := by standardize; exact AddMonoid.nsmul_succ k

instance [AddCommGroup R] : AddCommGroup (HMatrix I J R) where
  neg_add_cancel := by standardize; exact neg_add_cancel
  sub := (· - ·)
  sub_eq_add_neg := by standardize; exact sub_eq_add_neg
  zsmul k a := ★(k • a)
  zsmul_zero' := by standardize; exact zero_zsmul
  zsmul_succ' k := by standardize; exact SubNegMonoid.zsmul_succ' k
  zsmul_neg' k := by standardize; exact SubNegMonoid.zsmul_neg' k

variable {A : Type*}

instance [SMul A R] : SMul (Hy A) (HMatrix I J R) := ⟨fun a b => ★(a • b)⟩

instance [Semiring A] [AddCommMonoid R] [Module A R] :
    Module (Hy A) (HMatrix I J R) where
  one_smul := by standardize; exact one_smul _
  mul_smul := by standardize; exact mul_smul
  smul_zero := by standardize; exact smul_zero
  smul_add := by standardize; exact smul_add
  zero_smul := by standardize; exact zero_smul _
  add_smul := by standardize; exact add_smul

@[internal] def mul [Semiring R] [HIdx J]
    (x : HMatrix I J R) (y : HMatrix J K R) : HMatrix I K R :=
  ★ᵢ[J](x*y)

instance [Semiring R] [HIdx J] : HMul (HMatrix I J R) (HMatrix J K R) (HMatrix I K R) :=
  ⟨mul⟩

section
variable [HIdx I]

instance [Zero R] [One R] : One (HMatrix I I R) := ⟨★ᵢ[I](1)⟩
instance [Semiring R] : Mul (HMatrix I I R) := ⟨mul⟩

instance [Semiring R] : Semiring (HMatrix I I R) where
  mul_assoc := by standardize; exact mul_assoc
  one_mul := by standardize; exact one_mul
  mul_one := by standardize; exact mul_one
  left_distrib := by standardize; exact left_distrib
  right_distrib := by standardize; exact right_distrib
  zero_mul := by standardize; exact zero_mul
  mul_zero := by standardize; exact mul_zero
  natCast n := ★ᵢ[I](↑n)
  natCast_zero := by standardize; exact Nat.cast_zero
  natCast_succ k := by standardize; exact Nat.cast_succ k
  npow k a := ★ᵢ[I](a ^ k)
  npow_zero := by standardize; exact pow_zero
  npow_succ k := by standardize; exact (pow_succ · k)

instance [Ring R] : Ring (HMatrix I I R) where
  intCast k := ★ᵢ[I](↑k)
  intCast_ofNat k := by standardize; exact Int.cast_natCast k
  intCast_negSucc k := by standardize; exact AddGroupWithOne.intCast_negSucc k

instance [CommRing R] : Inv (HMatrix I I R) := ⟨fun x => ★ᵢ[I](x⁻¹)⟩

end
end HMatrix

variable {I J K : Obj} {R : Type*}

@[internal] def hdot [HIdx I] [Semiring R] (x y : I ⟶ᵢ fixed R) : Hy R :=
  ★ᵢ[I](x ⬝ᵥ y)

@[internal] def hcol (x : HMatrix I J R) (j : J) : I ⟶ᵢ fixed R :=
  ★(fun i => x i j)

@[internal] def hrow (x : HMatrix I J R) (i : I) : J ⟶ᵢ fixed R := ★(x i)

@[internal] def htrans (x : HMatrix I J R) : HMatrix J I R := ★(xᵀ)

@[internal] def hmvec [HIdx J] [Semiring R] (x : HMatrix I J R)
    (u : J ⟶ᵢ fixed R) : I ⟶ᵢ fixed R :=
  ★ᵢ[J](x *ᵥ u)

@[internal] def hsingle [HIdx I] [Zero R] (i : I) (c : Hy R) : I ⟶ᵢ fixed R :=
  ★ᵢ[I](Pi.single i c)

@[internal] def hdet [HIdx I] [CommRing R] (x : HMatrix I I R) : Hy R :=
  ★ᵢ[I](x.det)

namespace HMatrix
@[simp] theorem add_apply [Add R] (x y : HMatrix I J R) (i j) :
    (x+y) i j = x i j + y i j := by standardize; rfl
@[simp] theorem zero_apply [Zero R] (i : I) (j : J) : (0 : HMatrix I J R) i j = 0 := by
  standardize; rfl

@[simp] theorem neg_apply [Neg R] (x : HMatrix I J R) (i j) :
    (-x) i j = -x i j := by standardize; rfl
@[simp] theorem sub_apply [Sub R] (x y : HMatrix I J R) (i j) :
    (x-y) i j = x i j - y i j := by standardize; rfl
theorem smul_apply [Semiring R] (a : Hy R) (x : HMatrix I J R) (i j) :
    (a • x) i j = a * x i j := by standardize; rfl
end HMatrix

@[simp] theorem htrans_apply (x : HMatrix I J R) (i j) :
    htrans x j i = x i j := by standardize; rfl
@[simp] theorem hrow_apply (x : HMatrix I J R) (i j) :
    hrow x i j = x i j := by standardize; rfl
@[simp] theorem hcol_apply (x : HMatrix I J R) (i j) :
    hcol x j i = x i j := by standardize; rfl

theorem hmvec_mul [HIdx J] [HIdx K] [Semiring R]
    (x : HMatrix I J R) (y : HMatrix J K R) (u : K ⟶ᵢ fixed R) :
    hmvec (x*y) u = hmvec x (hmvec y u) := by
  standardize
  rw [mulVec_mulVec]

end OAI.NumberTheory.RankCircuits.NSA
