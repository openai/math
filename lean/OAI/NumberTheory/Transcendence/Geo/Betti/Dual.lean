module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Support
public import OAI.NumberTheory.Transcendence.Geo.Betti.Theta

/-!
# Betti trace and duality definitions

For a compact pair with complex-manifold open.

* Trace on top-degree relative cohomology, normalized on each local
  point orientation class.
* Pairing (in order: ordinary-then-relative), via cup product and trace.
* Coevaluation class on the product: ordinary-then-relative. Directly
  the image of the diagonal Thom class with **no sign**. Consequently
  this inverts the pairing with reversed order (relative-then-ordinary),
  so inverting the pairing as defined here involves signs.

Definitions independent of duality inputs. `CompactPair` is the general
setup for trace; add finiteness for the coevaluation theorem.
-/

@[expose] public section
noncomputable section

open Set

namespace OAI.NumberTheory.Transcendence.Betti

open Analytic

variable (R : Type) [CommRing R]
  {X D U : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U]
  [Plots U]
  {i k : ℤ}

/-- A regular pair with compact total space and complex-manifold open
complement. -/
structure CompactPair (b : C(D, X)) (j : C(U, X)) (d : ℕ) : Prop extends SupportPair b j where
  disjoint : Disjoint (range b) (range j)
  compact : CompactSpace X
  dim : PureDim U d

section Pair

variable (b : C(D, X)) (j : C(U, X)) (d : ℕ)

variable {R} in
def IsTrace (b : C(D, X)) (j : C(U, X)) (d : ℕ)
    (tr : relCohom R b (2*d) →ₗ[R] R) : Prop :=
  ∀ (x : U) (g : range b ⊆ {j x}ᶜ) (m : MapsTo j {x}ᶜ {j x}ᶜ)
    (c : subH R {j x}ᶜ (2*d)), subPull R j m _ c = theta R d {x} →
    tr (fromSub R b g _ c) = 1

def traceMap (b : C(D, X)) (j : C(U, X)) (d : ℕ) :
    relCohom R b (2*d) →ₗ[R] R :=
  @Classical.epsilon _ ⟨0⟩ (IsTrace b j d)

variable {R} in
def dualPair (b : C(D, X)) (j : C(U, X)) (d : ℕ) (h : i+k=2*d) :
    cohom R U i →ₗ[R] relCohom R b k →ₗ[R] R :=
  (supportCup b j h).compr₂ (traceMap R b j d)

lemma dualPair_apply (h : i+k=2*d) (x : cohom R U i) (y : relCohom R b k) :
    dualPair b j d h x y = traceMap R b j d (supportCup b j h x y) := rfl

/-- The graph, as a set in U × X. -/
abbrev graphSet (j : C(U, X)) : Set (U × X) := Function.graph j

variable {R} in
def IsDiagonalClass (b : C(D, X)) (j : C(U, X)) (d : ℕ)
    (z : relCohom R ((ContinuousMap.id U).prodMap b) (2*d)) : Prop :=
  ∃ (g : range ((ContinuousMap.id U).prodMap b) ⊆ (graphSet j)ᶜ)
    (m : MapsTo ((ContinuousMap.id U).prodMap j) (diagonal U)ᶜ (graphSet j)ᶜ)
    (c : subH R (graphSet j)ᶜ (2*d)),
    subPull R _ m _ c = theta R d (diagonal U) ∧
    fromSub R _ g _ c = z

def diagonalClass (b : C(D, X)) (j : C(U, X)) (d : ℕ) :
    relCohom R ((ContinuousMap.id U).prodMap b) (2*d) :=
  @Classical.epsilon _ ⟨0⟩ (IsDiagonalClass b j d)

end Pair

/-- Trace in the absolute compact case. -/
def compactTrace (X : Type) [TopologicalSpace X] [Plots X] (d : ℕ) :
    cohom R X (2*d) →ₗ[R] R :=
  @Classical.epsilon _ ⟨0⟩ fun t => ∀ x : X, t (πH R _ _ (theta R d {x})) = 1

end OAI.NumberTheory.Transcendence.Betti
