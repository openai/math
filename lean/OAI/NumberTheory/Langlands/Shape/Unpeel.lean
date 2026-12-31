module

public import OAI.NumberTheory.Langlands.Shape.ShapeReorder

/-!
# Append passive slots, re-frame and reorder
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Shape

open scoped Ac

variable {C : Ac} [Tensor C] {s t : Shape} {X Y : s.pos → C}

variable {u : Shape} {e : (s.pair u).pos ≃ t.pos} {A : u.pos → C}
  {X' Y' : t.pos → C}

/-- Expose `s` out of `t`, with passive slots `A`. -/
structure Unpeel (e : (s.pair u).pos ≃ t.pos) (A : u.pos → C)
    (X : s.pos → C) (X' : t.pos → C) where
  active : ∀ i, IsoA (X i) (X' (e (.inl i)))
  passive : ∀ j, IsoA (A j) (X' (e (.inr j)))

namespace Unpeel

variable (a : Unpeel e A X X') (b : Unpeel e A Y Y')

def slots (i : (s.pair u).pos) : IsoA (Sum.elim X A i) (X' (e i)) :=
  Sum.casesOn i a.active a.passive

/-- Append passive factors and reorder. -/
def frame : IsoA (s.eval X ⊗ₒ u.eval A) (t.eval X') :=
  ((s.pair u).iso a.slots).trans ((s.pair u).reorder t e X')

theorem natural (f : ∀ i, Mor (X i) (Y i)) (g : ∀ j, Mor (X' j) (Y' j))
    (hf : ∀ i, f i ≫ₐ (b.active i).hom = (a.active i).hom ≫ₐ g (e (.inl i)))
    (hg : ∀ i, (b.passive i).hom = (a.passive i).hom ≫ₐ g (e (.inr i))) :
    s.map f ⊗ₐ aid (u.eval A) ≫ₐ b.frame.hom = a.frame.hom ≫ₐ t.map g := by
  let h (i : (s.pair u).pos) : Mor (Sum.elim X A i) (Sum.elim Y A i) :=
    Sum.casesOn i f (fun j => aid (A j))
  have hx : (fun i => h i ≫ₐ (b.slots i).hom) = fun i => (a.slots i).hom ≫ₐ g (e i) := by
    funext i
    cases i with
    | inl i => exact hf i
    | inr i => exact (Mor.aid_seq _).trans (hg i)
  rw [← u.map_aid A]
  change (s.pair u).map h ≫ₐ (s.pair u).map (fun i => (b.slots i).hom) ≫ₐ
      ((s.pair u).reorder t e Y').hom =
    ((s.pair u).map (fun i => (a.slots i).hom) ≫ₐ ((s.pair u).reorder t e X').hom) ≫ₐ _
  rw [← Mor.seq_assoc, ← map_seq, hx, map_seq, Mor.seq_assoc, reorder_nat, Mor.seq_assoc]

end Unpeel
end OAI.NumberTheory.Langlands.Shape
