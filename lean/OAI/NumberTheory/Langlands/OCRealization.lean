module

public import OAI.NumberTheory.Langlands.OC.Mat.Budget
public import OAI.NumberTheory.Langlands.OC.Wire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
public import OAI.NumberTheory.Langlands.Base.Basic

/-!
# Ordinary coordinate data

For Paper 1 Definition `amb:ordinary`. Smaller axiomatization intended
for use with `ArithmeticIntersections.Arith.Full` categories. Here one can work over a
single number field (`Data.Good`, data at other fields ignored), or over
all fields simultaneously (`Data.Full`). See `Realization` for
compatibility with a base.

Implementation:

* We specify arrows on all matrix types but require the axioms
  only on admissible matrices.
* We use all `Space`s, without a choice of skeleton. Repeated
  presentations (e.g. as one space, or as tensor of two) are kept
  (these are `Wire`s), so tensor is strict on objects of the
  realization. Comparison isos are realized identity matrices.
* We only require rank normalization on the register.

# Ordinary coordinates on a base

For Paper 1 Definition `amb:ordinary`. The base stores the designated
places and constant scalar action. This specifies ordinary coordinates
at a given scale compatible with those designations.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open ArithmeticIntersections
open scoped Ac

variable {s : Scale} {R : Arith}

/-- Evaluate a wire in bundles. Compatible with the various categories
on bundles. -/
abbrev Wire.bundle (X : Wire s) (atom : Space s → R.Bundle) : R.Bundle :=
  X.shape.fold R.unit Arith.Bundle.tensor
    (Measurements.Directed.Ports.vectors X.shape (fun i ↦ atom (X.lab i)))

structure Data (s : Scale) (R : Arith) where
  atom : Space s → R.Bundle
  map {F : LField} (A B : Wire s) :
    Mat A.space B.space F → Mor (A.bundle atom).gen (B.bundle atom).gen
  twist {F : LField} : Divisor s F → R.Twist

structure TwistLaw {F : LField} (t : Divisor s F → R.Twist) : Prop where
  add (m n) : t (m + n) = t m + t n
  mono : Monotone t
  deg (m) : (t m).deg = m.deg
  sup (m n) : IsLUB {(t m).form, (t n).form} (t (m ⊔ n)).form

namespace Data

variable (d : Data s R)

abbrev obj (A : Wire s) := A.bundle d.atom

structure Good (F : LField) : Prop where
  neutral (X) : (d.atom X).Neutral
  rank_reg : (d.atom (.reg s)).rank = 1
  twistLaw : TwistLaw (d.twist (F := F))
  budget {A B M} {m : Divisor s F} (h : Mat.Budget M m) :
    (d.obj A).Budget (d.obj B) (d.map A B M) (d.twist m)
  congr {A B M N} : Mat.Admissible M → (∀ᶠ i in s.U, M i = N i) →
    d.map (F := F) A B M = d.map A B N
  id (A) : d.map (F := F) A A (.id _) = aid _
  add {A B M N} : Mat.Admissible M → Mat.Admissible N →
    d.map (F := F) A B (M + N) = d.map A B M + d.map A B N
  seq {A B C M N} : Mat.Admissible M → Mat.Admissible N →
    d.map (F := F) A C (M.seq N) = d.map A B M ≫ₐ d.map B C N
  tensor {A B A' B' M N} : Mat.Admissible M → Mat.Admissible N →
    d.map (F := F) (.pair A A') (.pair B B') (M.tensor N) = d.map A B M ⊗ₐ d.map A' B' N
  braid (A B) : d.map (F := F) (.pair A B) (.pair B A) (.braid _ _) =
    (tBraid (d.obj A).gen (d.obj B).gen).hom
  assoc (A B C) :
    d.map (F := F) (.pair (.pair A B) C) (.pair A (.pair B C)) (.assoc _ _ _) =
      (tAssoc (d.obj A).gen (d.obj B).gen (d.obj C).gen).hom
  lUnit (A) : d.map (F := F) (.pair .one A) A (.lUnit _) = (tLUnit (d.obj A).gen).hom
  rUnit (A) : d.map (F := F) (.pair A .one) A (.rUnit _) = (tRUnit (d.obj A).gen).hom

structure Full : Prop where
  good (F) : d.Good F
  incl {F E : LField} (h : F ≤ E) {A B M} (hm : Mat.Admissible M) :
    d.map A B (M.map (LField.incl h)) = d.map A B M
  pull {F E : LField} (h : F ≤ E) (m) : d.twist (Divisor.pull m h) = d.twist m

end Data

end OAI.NumberTheory.Langlands.OC

namespace OAI.NumberTheory.Langlands.OC


structure Realization (s : Scale) (B : Base) extends Data s B.R where
  full : toData.Full
  path {F : LField} (v : Place F) (t) :
    twist (.single s v t) = (B.place F v).twist t
  scalar {F : LField} (x : F) :
    map .one .one (.scalar fun _ ↦ x) =
      B.R.unit.map B.R.unit (B.scalar (F.emb x))

lemma Realization.good {s : Scale} {B : Base} (r : Realization s B) (F : LField) :
    r.toData.Good F := r.full.good F

end OAI.NumberTheory.Langlands.OC

namespace OAI.NumberTheory.Langlands.Base

open OC

/-- The base admits ordinary coordinates (at some scale). -/
def Ordinary (B : Base) : Prop :=
  ∃ s, Nonempty (Realization s B)

end OAI.NumberTheory.Langlands.Base
