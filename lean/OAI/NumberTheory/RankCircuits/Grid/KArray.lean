module
public import OAI.NumberTheory.RankCircuits.Square.Fields

/-! Internal field array notation. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.NF

open NSA

variable {k : NF} {I : Obj} {J : Obj}

section

instance : Zero (I ⟶ᵢ k.K) := ⟨★(0)⟩
instance : One (I ⟶ᵢ k.K) := ⟨★(1)⟩
instance : Add (I ⟶ᵢ k.K) := ⟨fun x y => ★(x+y)⟩
instance : Sub (I ⟶ᵢ k.K) := ⟨fun x y => ★(x-y)⟩
instance : Neg (I ⟶ᵢ k.K) := ⟨fun x => ★(-x)⟩
instance : Mul (I ⟶ᵢ k.K) := ⟨fun x y => ★(x*y)⟩
instance : Div (I ⟶ᵢ k.K) := ⟨fun x y => ★(x/y)⟩
instance : Inv (I ⟶ᵢ k.K) := ⟨fun x => ★(x⁻¹)⟩

variable (x y : I ⟶ᵢ k.K) (a : I)

theorem row_zero : (0 : I ⟶ᵢ k.K) a = 0 := by standardize; rfl
theorem row_one : (1 : I ⟶ᵢ k.K) a = 1 := by standardize; rfl
theorem row_add : (x+y) a = x a+y a := by standardize; rfl
theorem row_sub : (x-y) a = x a-y a := by standardize; rfl
theorem row_neg : (-x) a = -x a := by standardize; rfl
theorem row_mul : (x*y) a = x a*y a := by standardize; rfl
theorem row_div : (x/y) a = x a/y a := by standardize; rfl
theorem row_inv : (x⁻¹) a = (x a)⁻¹ := by standardize; rfl

end

instance : Zero (I ⟶ᵢ J ⟶ᵢ k.K) := ⟨★(0)⟩
instance : One (I ⟶ᵢ J ⟶ᵢ k.K) := ⟨★(1)⟩
instance : Add (I ⟶ᵢ J ⟶ᵢ k.K) := ⟨fun x y => ★(x+y)⟩
instance : Sub (I ⟶ᵢ J ⟶ᵢ k.K) := ⟨fun x y => ★(x-y)⟩
instance : Neg (I ⟶ᵢ J ⟶ᵢ k.K) := ⟨fun x => ★(-x)⟩
instance : Mul (I ⟶ᵢ J ⟶ᵢ k.K) := ⟨fun x y => ★(x*y)⟩
instance : Div (I ⟶ᵢ J ⟶ᵢ k.K) := ⟨fun x y => ★(x/y)⟩
instance : Inv (I ⟶ᵢ J ⟶ᵢ k.K) := ⟨fun x => ★(x⁻¹)⟩

variable (x y : I ⟶ᵢ J ⟶ᵢ k.K) (a : I)

theorem rows_zero : (0 : I ⟶ᵢ J ⟶ᵢ k.K) a = 0 := by standardize; rfl
theorem rows_one : (1 : I ⟶ᵢ J ⟶ᵢ k.K) a = 1 := by standardize; rfl
theorem rows_add : (x+y) a = x a+y a := by standardize; rfl
theorem rows_sub : (x-y) a = x a-y a := by standardize; rfl
theorem rows_neg : (-x) a = -x a := by standardize; rfl
theorem rows_mul : (x*y) a = x a*y a := by standardize; rfl
theorem rows_div : (x/y) a = x a/y a := by standardize; rfl
theorem rows_inv : (x⁻¹) a = (x a)⁻¹ := by standardize; rfl

end OAI.NumberTheory.RankCircuits.Square.NF
