module
public import OAI.NumberTheory.RankCircuits.HGrid

/-! Grid array notation. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open NSA

variable {n : ℕˢ}

instance : SMul ℤˢ (HGrid n) := ⟨fun x y => ★(x • y)⟩
instance : SMul ℕˢ (HGrid n) := ⟨fun x y => ★(x • y)⟩

variable {I : Obj}

instance : Zero (I ⟶ᵢ HGrid n) := ⟨★(0)⟩
instance : Add (I ⟶ᵢ HGrid n) := ⟨fun x y => ★(x+y)⟩
instance : Sub (I ⟶ᵢ HGrid n) := ⟨fun x y => ★(x-y)⟩
instance : Neg (I ⟶ᵢ HGrid n) := ⟨fun x => ★(-x)⟩
instance : SMul ℤˢ (I ⟶ᵢ HGrid n) := ⟨fun x y => ★(x • y)⟩
instance : SMul ℕˢ (I ⟶ᵢ HGrid n) := ⟨fun x y => ★(x • y)⟩

instance : Nonempty (I ⟶ᵢ HGrid n) := ⟨0⟩

end OAI.NumberTheory.RankCircuits.EC
