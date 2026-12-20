module
public import OAI.NumberTheory.RankCircuits.NSA.Algebra
public import OAI.NumberTheory.RankCircuits.EC.Torus

/-!
Internal Grid type. Limited notation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open NSA

@[internal] def HGrid (n : ℕˢ) : Obj := ★(Grid n)

variable (n : ℕˢ)

instance : Zero (HGrid n) := ⟨★(0)⟩
instance : Add (HGrid n) := ⟨fun x y => ★(x + y)⟩
instance : Neg (HGrid n) := ⟨fun x => ★(-x)⟩
instance : Sub (HGrid n) := ⟨fun x y => ★(x - y)⟩

instance : Nonempty (HGrid n) := ⟨0⟩

theorem HGrid.finite (h : n ≠ 0) : HFinite (HGrid n) := by
  standardize with h
  let : NeZero n := ⟨h⟩
  infer_instance

instance [h : NeZero n] : HFinite (HGrid n) :=
  HGrid.finite n (NeZero.ne _)

@[internal] def HGrid.val {n : ℕˢ} (x : HGrid n) : Hy Pt := ★((x : Pt))

theorem HGrid.card (h : n ≠ 0) : hcard (HGrid n) = n ^ 2 := by
  standardize with h
  let : NeZero n := ⟨h⟩
  exact Nat.card_eq_fintype_card.trans Grid.card

end OAI.NumberTheory.RankCircuits.EC
