module

public import OAI.NumberTheory.Langlands.FRep.FRepClass
public import Mathlib.GroupTheory.Index
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Simple eigenvalue on tensor powers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG

/-- Nonzero, semisimple, multiplicity free. -/
structure Solitary {k G : Type} [Field k] [Group G] (X : FRep k G) : Prop where
  dim : 0 < X.dim
  ss : X.Semisimple
  one : ∀ S : FRep k G, S.Simple → S.homDim X ≤ 1

/--
For any continuous representation that's irreducible on every open subgroup of finite index,
and any tensor exponent, some element acts on that tensor power with a simple eigenvalue.
More generally the same holds under multiplicity-free restriction (as in `exists_solo`).
Moreover having a simple eigenvalue on the tensor power is always an open condition.

Used in P8 Forward to extract exposed eigenvalues.
-/
class SimpleEigenAPI : Prop where
  exists_simple {k G : Type} [Field k] [TopologicalSpace k]
    [IsTopologicalRing k] [T1Space k] [IsAlgClosed k] [DecidableEq k] [CharZero k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : FRep k G) (hc : X.IsContinuous)
    (hi : ∀ H : Subgroup G, IsOpen (H : Set G) → H.FiniteIndex → (X.comp H.subtype).Simple)
    (d : ℕ) : ∃ g : G, ∃ a : k, ((X.cl ^ d).roots g).count a = 1

  exists_solo {k G : Type} [Field k] [TopologicalSpace k]
    [IsTopologicalRing k] [T1Space k] [IsAlgClosed k] [DecidableEq k] [CharZero k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : FRep k G) (hc : X.IsContinuous)
    (hi : ∀ H : Subgroup G, IsOpen (H : Set G) → H.FiniteIndex → Solitary (X.comp H.subtype))
    (d : ℕ) : ∃ g : G, ∃ a : k, ((X.cl ^ d).roots g).count a = 1

  isOpen_simple {k G : Type} [Field k] [TopologicalSpace k]
    [IsTopologicalRing k] [T1Space k] [IsAlgClosed k] [DecidableEq k] [CharZero k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : FRep k G) (hc : X.IsContinuous) (d : ℕ) :
    IsOpen {g : G | ∃ a : k, ((X.cl ^ d).roots g).count a = 1}

end OAI.NumberTheory.Langlands.LAG
