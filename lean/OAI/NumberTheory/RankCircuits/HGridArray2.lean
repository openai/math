module
public import OAI.NumberTheory.RankCircuits.HGridArray

/-! Grid array notation, two indices. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open NSA

variable {n : ℕˢ} {I : Obj} {J : Obj}

instance : Zero (I ⟶ᵢ J ⟶ᵢ HGrid n) := ⟨★(0)⟩
instance : Add (I ⟶ᵢ J ⟶ᵢ HGrid n) := ⟨fun x y => ★(x+y)⟩
instance : Sub (I ⟶ᵢ J ⟶ᵢ HGrid n) := ⟨fun x y => ★(x-y)⟩
instance : Neg (I ⟶ᵢ J ⟶ᵢ HGrid n) := ⟨fun x => ★(-x)⟩
instance : SMul ℤˢ (I ⟶ᵢ J ⟶ᵢ HGrid n) := ⟨fun x y => ★(x • y)⟩
instance : SMul ℕˢ (I ⟶ᵢ J ⟶ᵢ HGrid n) := ⟨fun x y => ★(x • y)⟩

instance : Nonempty (I ⟶ᵢ J ⟶ᵢ HGrid n) := ⟨0⟩

end OAI.NumberTheory.RankCircuits.EC
