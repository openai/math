module

public import OAI.NumberTheory.Langlands.Shape

/-!
# Batch tensor isomorphisms

Index a batch by an arbitrary `Shape s`. For `X : s.pos → C`,
`s.eval X` is the batch product. This operation is strong symmetric
monoidal (but not additive).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- Tensor interchange. -/
def tInterchange {C : Ac} [SemTensor C] (W X Y Z : C) :
    IsoA ((W ⊗ₒ X) ⊗ₒ (Y ⊗ₒ Z)) ((W ⊗ₒ Y) ⊗ₒ (X ⊗ₒ Z)) :=
  (tAssoc ..).trans <|
  ((IsoA.refl W).tensor <|
    (tAssoc ..).symm.trans <|
    ((tBraid ..).tensor (.refl Z)).trans (tAssoc ..)).trans <|
  (tAssoc ..).symm

namespace Shape

/-- Convenience: shape with n positions. -/
def chain : ℕ → Shape
  | 0 => .one
  | n+1 => .pair .leaf (chain n)

@[simp] theorem card_pos_chain (n : ℕ) : Fintype.card (chain n).pos = n := by
  induction n with
  | zero => exact Fintype.card_empty
  | succ n ih =>
    change Fintype.card (Unit ⊕ (chain n).pos) = n+1
    rw [Fintype.card_sum, ih, Fintype.card_unit, add_comm]

variable {C : Ac} [Tensor C]

/-- Batch of identical objects. -/
abbrev pow (s : Shape) (X : C) : C :=
  s.eval (fun _ => X)

/-- Multiply two batches, pointwise. -/
def mul (s : Shape) (X Y : s.pos → C) :
    IsoA (s.eval X ⊗ₒ s.eval Y) (s.eval (fun i => X i ⊗ₒ Y i)) :=
  Shape.rec (motive := fun s => ∀ (X Y : s.pos → C),
      IsoA (s.eval X ⊗ₒ s.eval Y) (s.eval (fun i => X i ⊗ₒ Y i)))
    (fun _ _ => tLUnit _)
    (fun _ _ => .refl _)
    (fun _ _ l r X Y => (tInterchange ..).trans <|
      (l (fun i => X (.inl i)) (fun i => Y (.inl i))).tensor
      (r (fun i => X (.inr i)) (fun i => Y (.inr i)))) s X Y

/-- Batch of the unit. -/
def unit (s : Shape) (C : Ac) [Tensor C] : IsoA (tUnit C) (s.pow (tUnit C)) :=
  Shape.rec (motive := fun s => IsoA (tUnit C) (s.pow (tUnit C)))
    (.refl _) (.refl _)
    (fun _ _ l r => (tLUnit _).symm.trans (l.tensor r)) s

end Shape
end OAI.NumberTheory.Langlands
