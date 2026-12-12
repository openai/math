module

public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Semialgebraic spaces

The real-closed-field geometry used for triangulation, computability of Betti
homology and the Kontsevich--Zagier definition of periods (Paper 1 §§M, A).

We give a small definability calculus suitable for concrete geometric spaces.
Coefficients `k : Set ℝ` are arbitrary. Taking `k = ∅` means definable over
the real algebraic numbers. The equivalence with finite Boolean
combinations of polynomial inequalities (semialgebraicity) uses quantifier
elimination.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace OAI.NumberTheory.Transcendence.Geo

/-- Designate any collection of real coordinates on `X`, even an infinite family.
These will be used for defining semialgebraicity on X. -/
class SACoord (X : Type*) where
  /-- Predicate marking the designated coordinates. -/
  isCoord : (X → ℝ) → Prop

open SACoord

variable {X Y : Type*} [SACoord X] [SACoord Y]

instance : SACoord ℝ := ⟨fun f => f = id⟩

instance : SACoord (X × Y) where
  isCoord f :=
    (∃ g, isCoord g ∧ f = g ∘ Prod.fst) ∨
    ∃ g, isCoord g ∧ f = g ∘ Prod.snd

instance (p : X → Prop) : SACoord (Subtype p) where
  isCoord f := ∃ g, isCoord g ∧ f = g ∘ Subtype.val

instance {ι : Type*} {X : ι → Type*} [∀ i, SACoord (X i)] : SACoord (∀ i, X i) where
  isCoord f := ∃ i g, isCoord g ∧ f = g ∘ (fun x => x i)

open Classical in
instance : SACoord Prop := ⟨fun f => f = fun p => if p then 1 else 0⟩

namespace SA

/-- Atomic formulas in three variables. We allow dummy variables. -/
inductive Atomic (k : Set ℝ) : (ℝ → ℝ → ℝ → Prop) → Prop where
  | eq : Atomic k (fun x y _ => x = y)
  | lt : Atomic k (fun x y _ => x < y)
  | add : Atomic k (fun x y z => x + y = z)
  | mul : Atomic k (fun x y z => x * y = z)
  | zero : Atomic k (fun x _ _ => x = 0)
  | one : Atomic k (fun x _ _ => x = 1)
  | param (t : ℝ) (h : t ∈ k) : Atomic k (fun x _ _ => x = t)

/-- Predicates given by real first-order formulas in finitely many
coordinates. -/
inductive Raw (k : Set ℝ) : {X : Type u} → [SACoord X] → (X → Prop) → Prop where
  | atom {X : Type u} [SACoord X] {r : ℝ → ℝ → ℝ → Prop} {a b c : X → ℝ} :
      Atomic k r → isCoord a → isCoord b → isCoord c →
      Raw k (fun x => r (a x) (b x) (c x))
  | and {X : Type u} [SACoord X] {p q : X → Prop} :
      Raw k p → Raw k q → Raw k (fun x => p x ∧ q x)
  | not {X : Type u} [SACoord X] {p : X → Prop} :
      Raw k p → Raw k (fun x => ¬p x)
  | ex {X : Type u} [SACoord X] {p : X × ℝ → Prop} :
      Raw k p → Raw k (fun x => ∃ y, p (x,y))

end SA

/-- Semialgebraic over `k`. Each designated output coordinate is given
as a function of finitely many input coordinates, definable in the ordered
real field with parameters in `k`.

Taking `k = ∅` describes semialgebraicity over the real algebraic numbers.

For a semialgebraic subset `s` write `SA k (fun x => x ∈ s)`. -/
structure SA (k : Set ℝ) (f : X → Y) : Prop where
  coord : ∀ ⦃c⦄, isCoord c →
    SA.Raw k (fun p : X × ℝ => c (f p.1) = p.2)

/-- An object identifiable with a semialgebraic set, ignoring topology.
Equality on it and quantification over it preserve semialgebraicity. -/
class SAObject (k : Set ℝ) (X : Type*) [SACoord X] : Prop where
  exists_equiv : ∃ (n : ℕ) (s : Set (Fin n → ℝ)) (e : X ≃ s),
    SA k (fun x => x ∈ s) ∧ SA k e ∧ SA k e.symm

/-- A space identifiable with a semialgebraic set. -/
class SASpace (k : Set ℝ) (X : Type*) [SACoord X] [TopologicalSpace X] : Prop where
  exists_homeomorph : ∃ (n : ℕ) (s : Set (Fin n → ℝ)) (e : X ≃ₜ s),
    SA k (fun x => x ∈ s) ∧ SA k e ∧ SA k e.symm

end OAI.NumberTheory.Transcendence.Geo
