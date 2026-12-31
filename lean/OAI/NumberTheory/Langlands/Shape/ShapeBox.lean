module

public import OAI.NumberTheory.Langlands.Shape
public import OAI.NumberTheory.Langlands.TensorSb

/-!
# Tensor boxes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Shape

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] {s t : Shape} {X Y : s.pos → C}

/-- Rectangle subobject of a tensor product. -/
def box (s : Shape) {X : s.pos → C} (p : ∀ i, Sb (X i)) : Sb (s.eval X) :=
  Shape.rec (motive := fun s => (X : s.pos → C) → (∀ i, Sb (X i)) → Sb (s.eval X))
    (fun _ _ => ⊤)
    (fun _ q => q ())
    (fun _ _ l r Y q =>
      (l (fun i => Y (.inl i)) (fun i => q (.inl i))).tensor
        (r (fun i => Y (.inr i)) (fun i => q (.inr i))))
    s X p

theorem box_one {X : one.pos → C} (p : ∀ i, Sb (X i)) : one.box p = ⊤ := rfl

theorem box_leaf {X : leaf.pos → C} (p : ∀ i, Sb (X i)) : leaf.box p = p () := rfl

theorem box_pair {X : (s.pair t).pos → C} (p : ∀ i, Sb (X i)) :
    (s.pair t).box p =
      (s.box (fun i => p (.inl i))).tensor (t.box (fun i => p (.inr i))) := rfl

end OAI.NumberTheory.Langlands.Shape
