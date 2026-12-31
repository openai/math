module

public import OAI.Probability.Langlands.Amal.Alg
public import OAI.NumberTheory.Langlands.ActionA.ModuleAction

/-!
# Combining slot operators

`pair` tensors the coefficients and combines labels in time order.
Thus it is functorial on disjoint (or commuting) placements.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal.Alg

open NumberTheory.Langlands

open scoped Ac

variable {E D : Type} [Monoid E] [Monoid D] {A : Ac.{0}} [Tensor A]
  {X X' X'' Y Y' Y'' Z Z' : A}

@[no_expose] def pairHom : Arr E X X' →+ Arr E Y Y' →+ Arr E (X ⊗ₒ Y) (X' ⊗ₒ Y') :=
  liftPair (fun e d a b => atom (e*d) (a ⊗ₐ b))
    (by intros; simp only [add_tMap, atom_add]) (by intros; simp only [tMap_add, atom_add])

def pair (f : Arr E X X') (g : Arr E Y Y') : Arr E (X ⊗ₒ Y) (X' ⊗ₒ Y') :=
  pairHom f g

@[simp] theorem pair_atom (e d : E) (a : Mor X X') (b : Mor Y Y') :
    pair (atom e a) (atom d b) = atom (e*d) (a ⊗ₐ b) := by
  unfold pair pairHom atom
  exact liftPair_single (fun e d a b => atom (e*d) (a ⊗ₐ b)) _ _ e d a b

theorem add_pair (f f' : Arr E X X') (g : Arr E Y Y') :
    pair (f+f') g = pair f g + pair f' g := by simp [pair]

theorem pair_add (f : Arr E X X') (g g' : Arr E Y Y') :
    pair f (g+g') = pair f g + pair f g' := by simp [pair]

attribute [local simp] add_pair pair_add Mor.add_seq Mor.seq_add

@[simp] theorem pair_aid :
    pair (aid (obj E X)) (aid (obj E Y)) = aid (obj E (X ⊗ₒ Y)) := by
  simp [aid_eq]

theorem push_pair (u : E →* D) (f : Arr E X X') (g : Arr E Y Y') :
    push u (pair f g) = pair (push u f) (push u g) := by
  induction f using ind with
  | add => simp [*]
  | atom => induction g using ind <;> simp [*]

theorem pair_inter (u v : E →* E) (h : ∀ e d, u e * v d = v d * u e)
    (f : Arr E X X') (f' : Arr E X' X'') (g : Arr E Y Y') (g' : Arr E Y' Y'') :
    pair (f ≫ₐ push u f') (push v g ≫ₐ g') =
      pair f (push v g) ≫ₐ pair (push u f') g' := by
  induction f using ind with
  | add => simp [*]
  | atom =>
    induction f' using ind with
    | add => simp [*]
    | atom =>
      induction g using ind with
      | add => simp only [push_add, Mor.add_seq, pair_add, *]
      | atom =>
        induction g' using ind with
        | add => simp only [Mor.seq_add, pair_add, *]
        | atom =>
          simp only [push_atom, atom_seq, pair_atom, tMap_seq_tMap]
          rw [mul_assoc, ← mul_assoc (u _), h, mul_assoc (v _), mul_assoc]

theorem pair_assoc (f : Arr E X X') (g : Arr E Y Y') (k : Arr E Z Z') :
    pair (pair f g) k ≫ₐ atom 1 (tAssoc _ _ _).hom =
      atom 1 (tAssoc _ _ _).hom ≫ₐ pair f (pair g k) := by
  induction f using ind with
  | add => simp [*]
  | atom =>
    induction g using ind with
    | add => simp [*]
    | atom =>
      induction k using ind with
      | add => simp only [pair_add, Mor.add_seq, Mor.seq_add, *]
      | atom => simp [mul_assoc, tAssoc_nat]

theorem pair_right (f : Arr E X X') (f' : Arr E X' X'') (b : Mor Y Y') (b' : Mor Y' Y'') :
    pair (f ≫ₐ f') (atom 1 (b ≫ₐ b')) =
      pair f (atom 1 b) ≫ₐ pair f' (atom 1 b') := by
  induction f using ind with
  | add => simp [*]
  | atom =>
    induction f' using ind with
    | add => simp only [Mor.seq_add, add_pair, *]
    | atom => simp [tMap_seq_tMap]

theorem pair_runit (f : Arr E X X') :
    pair f (atom 1 (aid (tUnit A))) ≫ₐ atom 1 (tRUnit _).hom =
      atom 1 (tRUnit _).hom ≫ₐ f := by
  induction f using ind with
  | add => simp [*]
  | atom => simp [tRUnit_nat]

theorem pair_rr (f : Arr E X X') (b : Mor Y Y') (c : Mor Z Z') :
    pair (pair f (atom 1 b)) (atom 1 c) ≫ₐ atom 1 (tAssoc _ _ _).hom =
    atom 1 (tAssoc _ _ _).hom ≫ₐ pair f (atom 1 (b ⊗ₐ c)) := by
  rw [pair_assoc, pair_atom, one_mul]

@[instance_reducible] def action (E : Type) [Monoid E] (A : Ac.{0}) [Tensor A] :
    ActionA (Alg E A) A where
  obj U Y := obj E (base U ⊗ₒ Y)
  map {U V} _ _ f b := pair (X := base U) (X' := base V) f (atom 1 b)
  map_aid U Y := pair_aid (X := base U) (Y := Y)
  map_seq f f' g g' := pair_right f f' g g'
  add_map f f' g := add_pair f f' (atom 1 g)
  map_add f b c := by erw [atom_add, pair_add]
  assoc U Y Z := (coeff E A).iso (tAssoc (base U) Y Z)
  assoc_nat f b c := pair_rr f b c
  unit U := (coeff E A).iso (tRUnit (base U))
  unit_nat f := pair_runit f

theorem action_map (f : Arr E X X') (b : Mor Y Y') :
    (action E A).map f b = pair f (atom 1 b) := rfl

end OAI.Probability.Langlands.Amal.Alg
