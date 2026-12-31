module

public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Hilbert representations: core definitions

Our automorphic unitary representations can be treated as
`HilbRep`s (strongly continuous representations), with predicate `HilbRep.Unitary`. As
a small proxy for the unitary dual, we use `HilbDual` (irreducible unitary representations
up to isometric equivalence, encoded by sets of matrix coefficients).

Representation Hilbert spaces live in the lowest universe. Nevertheless `G` itself can
be in a higher universe (e.g. if one wants to apply Schur's lemma in more generality).
-/

@[expose] public section

noncomputable section

universe u

open scoped InnerProductSpace

namespace OAI.NumberTheory.Langlands

/-- A representation of a topological group on a Hilbert space, with continuous orbit
maps. For locally compact groups (or unitary representations) this implies joint
continuity. -/
structure HilbRep (G : Type*) [Group G] [TopologicalSpace G] where
  V : Type
  [normed : NormedAddCommGroup V]
  [ips : InnerProductSpace ℂ V]
  [complete : CompleteSpace V]
  ρ : G →* V →L[ℂ] V
  continuous_ρ (x : V) : Continuous fun g => ρ g x

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace HilbRep

attribute [instance] normed ips complete

instance : CoeSort (HilbRep G) Type := ⟨V⟩

attribute [coe] V

variable (π σ : HilbRep G)

/-- The norm on the representation space is invariant. -/
def Unitary : Prop :=
  ∀ (g : G) (x : π), ‖π.ρ g x‖ = ‖x‖

/-- Stability of a subspace (not necessarily closed). -/
def Stable (S : Submodule ℂ π) : Prop :=
  ∀ (g : G) {x : π}, x ∈ S → π.ρ g x ∈ S

/-- Topologically irreducible. -/
def Irred : Prop :=
  Nontrivial π ∧
    ∀ (S : Submodule ℂ π), IsClosed (S : Set π) → π.Stable S → S = ⊥ ∨ S = ⊤

/-- Equivariance. Unbundled, so it can be used e.g. on a CLM or a linear isometry. -/
def Intertwines (f : π → σ) : Prop :=
  ∀ (g : G) (x : π), f (π.ρ g x) = σ.ρ g (f x)

/-- The representations are isometrically equivalent. -/
def IsIso : Prop :=
  ∃ e : π ≃ₗᵢ[ℂ] σ, π.Intertwines σ e

/-- The set of diagonal matrix coefficients. -/
def diagonal : Set (G → ℂ) :=
  Set.range (fun x : π => fun g => ⟪x, π.ρ g x⟫_ℂ)

end HilbRep

/-- The unitary dual. Equivalence classes are encoded by sets of diagonal matrix
coefficients. This is small when `G` is small. -/
structure HilbDual (G : Type u) [Group G] [TopologicalSpace G] where
  diagonal : Set (G → ℂ)
  exists_rep : ∃ π : HilbRep G, π.Unitary ∧ π.Irred ∧ π.diagonal = diagonal

/-- The class in the unitary dual. -/
def HilbRep.mkDual (π : HilbRep G) (hu : π.Unitary) (hi : π.Irred) : HilbDual G :=
  ⟨π.diagonal, π, hu, hi, rfl⟩

namespace HilbDual

variable (τ : HilbDual G)

/-- A representative. -/
def rep : HilbRep G :=
  τ.exists_rep.choose

lemma unitary : τ.rep.Unitary := τ.exists_rep.choose_spec.1
lemma irred : τ.rep.Irred := τ.exists_rep.choose_spec.2.1
lemma diagonal_rep : τ.rep.diagonal = τ.diagonal := τ.exists_rep.choose_spec.2.2

instance : Nontrivial τ.rep := τ.irred.1

end HilbDual

end OAI.NumberTheory.Langlands
