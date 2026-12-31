module

public import OAI.NumberTheory.Langlands.AbelConcrete
public import Mathlib.Order.BoundedOrder.Lattice

/-!
# Linear predicate systems

This is common language for the linear-algebra arguments across the papers. One works
in a context of wires (sorts), which for convenience are the objects of an additive
category `C`. Over each wire we have a lattice of predicates; think subspaces/subobjects.
These predicates are closed under positive primitive operations. (For that we normally
use binary biproducts to build larger contexts.) This module defines the raw data, the
notion of realizability via systems of subgroups, and a bundled realizable version.

Compare in particular P1, stabilization:linear-operations-and-disjoint-tensors. Taking
`C` to be the category of finite arrays of one sort with rational matrices as arrows
expresses a system on one word, as there. In other applications we can have more base
sorts and more maps, and e.g. use all the objects and maps of an abelian category.
-/

@[expose] public section

universe u v

namespace OAI.NumberTheory.Langlands

/-- Data of a predicate system on a base category. -/
structure RawPP (C : Ac.{u}) where
  /-- The predicates on each sort. -/
  pred : C → Type u
  latt {X : C} : Lattice (pred X)
  bound {X : C} : BoundedOrder (pred X)
  /-- Direct image. -/
  map {X Y : C} : Mor X Y → pred X → pred Y
  /-- Preimage. -/
  pre {X Y : C} : Mor X Y → pred Y → pred X

attribute [instance] RawPP.latt RawPP.bound

namespace RawPP

variable {C : Ac.{u}}

/-- Concrete points realizing a predicate system. The points form an additive functor to
abelian groups, with predicates realized as subgroups; inclusion of predicates is detected. -/
structure Model (S : RawPP C) extends ModelA.{u,v} C where
  mem {X} : S.pred X → El X → Prop
  le_iff {X} (p q : S.pred X) : p ≤ q ↔ ∀ x, mem p x → mem q x
  mem_top {X} (x : El X) : mem ⊤ x
  mem_bot {X} (x : El X) : mem ⊥ x ↔ x = 0
  mem_inf {X} (p q : S.pred X) (x) : mem (p ⊓ q) x ↔ mem p x ∧ mem q x
  mem_sup {X} (p q : S.pred X) (x) :
    mem (p ⊔ q) x ↔ ∃ y z, mem p y ∧ mem q z ∧ y + z = x
  mem_map {X Y} (f : Mor X Y) (p : S.pred X) (y) :
    mem (S.map f p) y ↔ ∃ x, mem p x ∧ act f x = y
  mem_pre {X Y} (f : Mor X Y) (q : S.pred Y) (x) :
    mem (S.pre f q) x ↔ mem q (act f x)
  mem_neg {X} (p : S.pred X) (x) : mem p (-x) ↔ mem p x

/-- Existence of a concrete realization, at the natural universe level. -/
def Sound (S : RawPP C) : Prop := Nonempty (Model.{u,u} S)

end RawPP

/-- A realizable predicate system. -/
structure PP (C : Ac.{u}) extends RawPP C where
  sound : toRawPP.Sound

instance {C : Ac} : Coe (PP C) (RawPP C) := ⟨PP.toRawPP⟩

end OAI.NumberTheory.Langlands
