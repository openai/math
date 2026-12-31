module

public import OAI.NumberTheory.Langlands.Recording.Layers.LayersSum
public import OAI.NumberTheory.Langlands.LayersAll
public import Mathlib.Order.PiLex
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Recording with a common right object

For P4. A specialization of `Record` (but lighter, no analysis imports).
Answers ordered lexicographically by **left** positions. Outcome sectors
have a common product shape: the permutation affects only the reference
flag. All constructions below make sense before passing to any faithful
rank quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac

/-- Simple desk for recording. -/
structure Desk (C : Ac) [Tensor C] (I L : Type) where
  left : I → C
  right : C
  sheet : ∀ i, Layers (left i ⊗ₒ right) L

scoped instance answerFinite {I L : Type} [Finite I] [Finite L] : Finite (Lex (I → L)) :=
  Finite.of_equiv _ toLex

namespace Desk

open CategoryTheory.Langlands

open Equiv

variable {C : Ac} [Tensor C] {I L S : Type}

abbrev Answer (I L : Type) := Lex (I → L)

variable (R : Desk C I L)

def restrict {J : Type} (e : J → I) : Desk C J L :=
  ⟨fun j => R.left (e j), R.right, fun j => R.sheet (e j)⟩

abbrev pair (i : I) := R.left i ⊗ₒ R.right

abbrev cell (l : I → L) (i : I) := (R.sheet i).obj (l i)

variable [Finite I]

/-- Sector output object for sector X and answer l. -/
abbrev piece (X : C) (l : I → L) := X ⊗ₒ tAll (R.cell l)

abbrev slot := tAll R.left ⊗ₒ tAll (fun _ : I => R.right)

abbrev sheets : Layers (tAll R.pair) (Answer I L) :=
  (Layers.tensorAll R.sheet).reindex ofLex

def matchIso (π : Perm I) : IsoA R.slot (tAll R.pair) :=
  ((IsoA.refl _).tensor (tAllPerm (fun _ => R.right) π)).trans (tAllMul ..)

def sectors (X : C) (π : Perm I) : Layers (X ⊗ₒ R.slot) (Answer I L) :=
  { (R.sheets.map (tLeft X)).move ((IsoA.refl X).tensor (R.matchIso π).symm) with
    obj := fun l => R.piece X (ofLex l)
    source := fun l => X ⊗ₒ tAll fun i => (R.sheet i).source (ofLex l i) }

abbrev pieces (X : S → C) (l : I → L) (s : S) := R.piece (X s) l

variable [Finite S]

abbrev block (X : S → C) (l : I → L) := bipro (R.pieces X l)

/-- Layer reading with the output blocks by answer. -/
@[instance_reducible]
def layers (X : S → C) (p : S → Perm I) : Layers (bipro X ⊗ₒ R.slot) (Answer I L) :=
  { (Layers.sum (fun s => R.sectors (X s) (p s))).move
      ((tRight R.slot).biproIso X).symm with
    obj := fun l => R.block X (ofLex l)
    source := fun l => bipro fun s => X s ⊗ₒ tAll fun i => (R.sheet i).source (ofLex l i) }

variable [Abel C] [LinearOrder I] [Finite L] [LinearOrder L]

/-- Desk sheets are valid gradings. -/
def Ready := ∀ i, (R.sheet i).Valid

lemma valid_sheets [TensorExact C] (h : R.Ready) : R.sheets.Valid :=
  ((Layers.adapted_tensorAll R.sheet (fun i => (h i).adapted)).reindex ofLex
    Pi.toLex_monotone).valid

lemma valid_sectors [TensorExact C] (h : R.Ready) (X : C) (π : Perm I) :
    (R.sectors X π).Valid :=
  (Layers.link_move ((R.sheets.map (tLeft X))) ((IsoA.refl X).tensor (R.matchIso π).symm)).valid
    ((R.valid_sheets h).map (tLeft_exact X))

variable {X : S → C} (p : S → Perm I)

lemma valid_layers [TensorExact C] (h : R.Ready) : (R.layers X p).Valid :=
  (Layers.link_move (Layers.sum (fun s => R.sectors (X s) (p s)))
    ((tRight R.slot).biproIso X).symm).valid
      (Layers.valid_sum _ (fun _ => R.valid_sectors h _ _))

/-- Read the original cut after propagation to the given answer block. -/
def cut (l : I → L) (U : Sb (bipro X)) : Sb (R.block X l) :=
  (R.layers X p).cut (toLex l) ((tRight R.slot).sub U)

lemma cut_mono (l : I → L) : Monotone (R.cut (X := X) p l) :=
  fun _ _ h => Mor.push_mono _ (Mor.pull_mono _ (sup_le_sup_right ((tRight _).sub_mono h) _))

lemma cut_bot [TensorExact C] (h : R.Ready) (l : I → L) :
    R.cut (X := X) p l ⊥ = ⊥ := by
  rw [cut, AF.sub_bot]
  exact (R.valid_layers p h).cut_bot _

lemma cut_top [TensorExact C] (h : R.Ready) (l : I → L) :
    R.cut (X := X) p l ⊤ = ⊤ := by
  rw [cut, AF.sub_top]
  exact (R.valid_layers p h).cut_top _

end Desk
end OAI.NumberTheory.Langlands.Recording
