module

public import OAI.NumberTheory.RankCircuits.Grid.KArray

/-!
Three-axis notation. See Grid/KArray.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA


namespace NF

variable {k : NF} {I : Obj} {J : Obj} {L : Obj}

instance : Zero (I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) := ⟨★(0)⟩
instance : One (I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) := ⟨★(1)⟩
instance : Add (I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) := ⟨fun x y => ★(x+y)⟩
instance : Sub (I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) := ⟨fun x y => ★(x-y)⟩
instance : Neg (I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) := ⟨fun x => ★(-x)⟩
instance : Mul (I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) := ⟨fun x y => ★(x*y)⟩
instance : Div (I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) := ⟨fun x y => ★(x/y)⟩
instance : Inv (I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) := ⟨fun x => ★(x⁻¹)⟩

variable (x y : I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) (a : I)

theorem stack_zero : (0 : I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) a = 0 := by standardize; rfl
theorem stack_one : (1 : I ⟶ᵢ J ⟶ᵢ L ⟶ᵢ k.K) a = 1 := by standardize; rfl
theorem stack_add : (x+y) a = x a+y a := by standardize; rfl
theorem stack_sub : (x-y) a = x a-y a := by standardize; rfl
theorem stack_neg : (-x) a = -x a := by standardize; rfl
theorem stack_mul : (x*y) a = x a*y a := by standardize; rfl
theorem stack_div : (x/y) a = x a/y a := by standardize; rfl
theorem stack_inv : (x⁻¹) a = (x a)⁻¹ := by standardize; rfl

end NF
end OAI.NumberTheory.RankCircuits.Square
