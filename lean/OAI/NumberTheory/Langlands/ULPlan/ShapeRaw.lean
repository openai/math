module

public import OAI.NumberTheory.Langlands.ULPlan.Tensor
public import OAI.NumberTheory.Langlands.Shape
public import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Raw representatives of tensors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac

open Filter

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{max u v}]

variable [∀ i, Tensor (C i)] [P.full.MulClosed] [P.full.UnitClosed] [P.Monoidal]
variable (s : Shape) (X X' : s.pos → P.cat)

/-- Compare raw representative with tensor of representatives. -/
def boxRep (i : I) :
    IsoA ((s.eval X).rep i) (s.eval (fun k => (X k).rep i)) :=
  Shape.rec (motive := fun s =>
      ∀ X : s.pos → P.cat, IsoA ((s.eval X).rep i) (s.eval (fun k => (X k).rep i)))
    (fun _ => .refl _)
    (fun _ => .refl _)
    (fun _ _ l r Y => (l (fun k => Y (.inl k))).tensor (r (fun k => Y (.inr k))))
    s X

/-- Tensor of arrows from representatives to given objects. -/
def boxOut {i : I} {Y : s.pos → C i} (f : ∀ k, Mor ((X k).rep i) (Y k)) :
    Mor ((s.eval X).rep i) (s.eval Y) :=
  (P.boxRep s X i).hom ≫ₐ s.map f

/-- Tensor of arrows on representatives. -/
def boxArr (i : I) (f : ∀ k, Mor ((X k).rep i) ((X' k).rep i)) :
    Mor ((s.eval X).rep i) ((s.eval X').rep i) :=
  P.boxOut s X f ≫ₐ (P.boxRep s X' i).inv

theorem boxSeq {i : I} {Y : s.pos → C i}
    (f : ∀ k, Mor ((X k).rep i) ((X' k).rep i))
    (g : ∀ k, Mor ((X' k).rep i) (Y k)) :
    P.boxArr s X X' i f ≫ₐ P.boxOut s X' g = P.boxOut s X (fun k => f k ≫ₐ g k) := by
  unfold boxArr boxOut
  rw [Mor.seq_assoc, IsoA.inv_hom_seq, Mor.seq_assoc, ← Shape.map_seq]

theorem boxArr_pair (t : Shape) (Y Y' : (s.pair t).pos → P.cat) (i : I)
    (f : ∀ k, Mor ((Y k).rep i) ((Y' k).rep i)) :
    P.boxArr (s.pair t) Y Y' i f =
      P.boxArr s (fun k => Y (.inl k)) (fun k => Y' (.inl k)) i (fun k => f (.inl k)) ⊗ₐ
      P.boxArr t (fun k => Y (.inr k)) (fun k => Y' (.inr k)) i (fun k => f (.inr k)) := by
  unfold boxArr boxOut
  rw [tMap_seq, tMap_seq]
  rfl

theorem map_boxArr (f : ∀ i k, Mor ((X k).rep i) ((X' k).rep i)) :
    P.map (s.eval X) (s.eval X') (fun i => P.boxArr s X X' i (f i)) =
      s.map (fun k => P.map (X k) (X' k) (fun i => f i k)) := by
  induction s with
  | one =>
    change P.map (tUnit _) (tUnit _) (fun _ => (aid _ ≫ₐ aid _) ≫ₐ aid _) = aid _
    simp only [Mor.aid_seq]
    exact P.map_aid _
  | leaf =>
    change P.map (X ()) (X' ()) (fun i => (aid _ ≫ₐ f i ()) ≫ₐ aid _) = _
    simp only [Mor.aid_seq, Mor.seq_aid]
    rfl
  | pair s t h k =>
    simp only [boxArr_pair]
    rw [Shape.map_pair,
      ← h _ _ (fun i j => f i (.inl j)),
      ← k _ _ (fun i j => f i (.inr j))]
    exact P.map_tensor ..

end OAI.NumberTheory.Langlands.ULPlan
