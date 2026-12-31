module

public import OAI.NumberTheory.Langlands.TensorCoherence
import OAI.NumberTheory.Langlands.SGBasic
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AcBasic

/-! Iterated tensorator along any shape. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped SG Ac

variable {G H : SG}

namespace Shape

theorem geval_one (x : one.pos → G) : one.geval x = G.one := rfl
theorem geval_leaf (x : leaf.pos → G) : leaf.geval x = x () := rfl
theorem geval_pair (s t : Shape) (x : (s.pair t).pos → G) :
    (s.pair t).geval x = s.geval (fun i => x (.inl i)) ⋄₉ t.geval (fun i => x (.inr i)) := rfl

/-- Tensor arrows. -/
def gmap (s : Shape) {x y : s.pos → G} (f : ∀ i, GA (x i) (y i)) :
    GA (s.geval x) (s.geval y) :=
  Shape.rec (motive := fun s => (x y : s.pos → G) → (∀ i, GA (x i) (y i)) →
      GA (s.geval x) (s.geval y))
    (fun _ _ _ => .id _)
    (fun _ _ f => f ())
    (fun _ _ l r x y f =>
      l (fun i => x (.inl i)) (fun i => y (.inl i)) (fun i => f (.inl i)) ⊗₉
      r (fun i => x (.inr i)) (fun i => y (.inr i)) (fun i => f (.inr i)))
    s x y f

theorem gmap_one {x y : one.pos → G} (f : ∀ i, GA (x i) (y i)) :
    one.gmap f = GA.id G.one := rfl

theorem gmap_leaf {x y : leaf.pos → G} (f : ∀ i, GA (x i) (y i)) :
    leaf.gmap f = f () := rfl

theorem gmap_pair (s t : Shape) {x y : (s.pair t).pos → G} (f : ∀ i, GA (x i) (y i)) :
    (s.pair t).gmap f =
      s.gmap (fun i => f (.inl i)) ⊗₉ t.gmap (fun i => f (.inr i)) := rfl

@[simp] theorem gmap_id (s : Shape) (x : s.pos → G) :
    s.gmap (fun i => .id (x i)) = .id _ := by
  induction s with
  | one | leaf => rfl
  | pair _ _ p q => rw [gmap_pair, p, q, GA.tensor_id]

theorem gmap_seq (s : Shape) {x y z : s.pos → G}
    (f : ∀ i, GA (x i) (y i)) (g : ∀ i, GA (y i) (z i)) :
    s.gmap (fun i => f i ≫₉ g i) = s.gmap f ≫₉ s.gmap g := by
  induction s with
  | one => exact (GA.id_seq _).symm
  | leaf => rfl
  | pair _ _ p q => rw [gmap_pair, p, q, GA.tensor_seq, gmap_pair, gmap_pair]

theorem gmap_inv (s : Shape) {x y : s.pos → G} (f : ∀ i, GA (x i) (y i)) :
    s.gmap (fun i => (f i).inv) = (s.gmap f).inv :=
  (GA.inv_eq_of_seq_eq (by rw [← gmap_seq]; simp)).symm

end Shape

namespace SGFun

open Shape

variable (F : SGFun G H)

/-- Iterated tensorator. -/
def fold (s : Shape) (x : s.pos → G) :
    GA (s.geval (fun i => F (x i))) (F (s.geval x)) :=
  Shape.rec (motive := fun s => (x : s.pos → G) →
      GA (s.geval (fun i => F (x i))) (F (s.geval x)))
    (fun _ => F.unit)
    (fun _ => .id _)
    (fun _ _ l r x =>
      l (fun i => x (.inl i)) ⊗₉ r (fun i => x (.inr i)) ≫₉ F.mul _ _)
    s x

theorem fold_one (x : one.pos → G) : F.fold one x = F.unit := rfl

theorem fold_leaf (x : leaf.pos → G) : F.fold leaf x = GA.id (F (x ())) := rfl

theorem fold_pair (s t : Shape) (x : (s.pair t).pos → G) :
    F.fold (s.pair t) x =
    F.fold s (fun i => x (.inl i)) ⊗₉ F.fold t (fun i => x (.inr i)) ≫₉ F.mul _ _ := rfl

theorem fold_nat (s : Shape) {x y : s.pos → G} (f : ∀ i, GA (x i) (y i)) :
    s.gmap (fun i => F.map (f i)) ≫₉ F.fold s y =
      F.fold s x ≫₉ F.map (s.gmap f) := by
  induction s with
  | one => simp only [gmap_one, fold_one, GA.id_seq, F.map_id, GA.seq_id]
  | leaf => simp only [gmap_leaf, fold_leaf, GA.id_seq, GA.seq_id]
  | pair s t p q =>
    rw [gmap_pair, gmap_pair, fold_pair, fold_pair, ← ra₉% GA.tensor_seq, p, q,
      ra₉% GA.tensor_seq, F.mul_nat, GA.seq_assoc]

end SGFun

namespace TFun

open Shape

variable {C D : Ac} [Tensor C] [Tensor D] (F : TFun C D)

/-- Iterated tensorator. -/
def fold (s : Shape) (x : s.pos → C) :
    IsoA (s.eval (fun i => F (x i))) (F (s.eval x)) :=
  F.core.fold s x

theorem fold_one (x : one.pos → C) : F.fold one x = F.unit := rfl

theorem fold_leaf (x : leaf.pos → C) : F.fold leaf x = IsoA.refl (F (x ())) := rfl

theorem fold_pair (s t : Shape) (x : (s.pair t).pos → C) :
    F.fold (s.pair t) x =
      ((F.fold s (fun i => x (.inl i))).tensor
        (F.fold t (fun i => x (.inr i)))).trans (F.mul _ _) := rfl

theorem fold_pair_hom (s t : Shape) (x : (s.pair t).pos → C) :
    (F.fold (s.pair t) x).hom =
      (F.fold s (fun i => x (.inl i))).hom ⊗ₐ
        (F.fold t (fun i => x (.inr i))).hom ≫ₐ (F.mul _ _).hom := rfl

theorem fold_nat (s : Shape) {x y : s.pos → C} (f : ∀ i, Mor (x i) (y i)) :
    s.map (fun i => F.map (f i)) ≫ₐ (F.fold s y).hom =
      (F.fold s x).hom ≫ₐ F.map (s.map f) := by
  induction s with
  | one => simp only [Shape.map_one, fold_one, Mor.aid_seq, F.map_aid, Mor.seq_aid]
  | leaf => simp only [map_leaf, fold_leaf, IsoA.refl_hom, Mor.aid_seq, Mor.seq_aid]
  | pair s t p q =>
    rw [map_pair, map_pair, fold_pair_hom, fold_pair_hom, ← raₐ% tMap_seq, p, q,
      raₐ% tMap_seq, F.mul_nat, Mor.seq_assoc]

end TFun

end OAI.NumberTheory.Langlands
