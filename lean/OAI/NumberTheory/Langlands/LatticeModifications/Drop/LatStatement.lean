module

public import OAI.NumberTheory.Langlands.Witt.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Affine descent for bounded free Witt lattices

This directory supplies the affine descent step in P4. We use an explicit
averaging argument across an integral cover of perfect rings. The statement we need is `Descent` below.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drop

open AG Function TopologicalSpace

variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ}
variable {A : Type} [CommRing A]
variable {B : Type} [CommRing B]

/-- Coordinate map. -/
def go (f : A →+* B) (v : Fin n → WittVector p A) : Fin n → WittVector p B :=
  fun i ↦ WittVector.map f (v i)

/-- Membership in the column span of the image of `M`. -/
def Belongs (M : Matrix (Fin n) (Fin n) (WittVector p A)) (f : A →+* B)
    (v : Fin n → WittVector p B) : Prop :=
  ∃ w, (M.map (WittVector.map f)).mulVec w = v

/-- We have a lattice on `B` which is constant on the fibers over `A`. -/
structure Form (A : Type) [CommRing A] [Algebra A B] (d : ℕ)
    (M : Matrix (Fin n) (Fin n) (WittVector p B)) : Prop where
  det : Associated M.det ((p : WittVector p B) ^ d)
  constant : ∀ {K : Type} [Field K] [IsAlgClosed K] (f g : B →+* K),
    f.comp (algebraMap A B) = g.comp (algebraMap A B) →
    ∀ v, Belongs M f v → Belongs M g v

/-- Hypotheses on the cover. -/
structure Roof (p : ℕ) (A B : Type) [CommRing A] [CommRing B] [Algebra A B] : Prop where
  injective : Injective (algebraMap A B)
  integral : Algebra.IsIntegral A B
  generated : ∃ s : Finset B, ∀ b : B, ∃ n : ℕ, b ^ (p ^ n) ∈ Algebra.adjoin A (s : Set B)

/--
Given a family of lattices on geometric points which is defined on `B`,
we can extend any element in a closed fiber to an element over `A` that is in
the lattice (after mapping to `B`).
-/
def Descent : Prop :=
  ∀ {p n : ℕ} [Fact p.Prime]
    {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
    [NoetherianSpace (PrimeSpectrum A)]
    {B : Type} [CommRing B] [PerfectRing B p]
    [Algebra A B] (_ : Roof p A B)
    {d : ℕ} {M : Matrix (Fin n) (Fin n) (WittVector p B)} (_ : Form A d M)
    {K : Type} [Field K] [IsAlgClosed K] (x : B →+* K)
    (_ : Surjective (x.comp (algebraMap A B)))
    (v : Fin n → WittVector p K) (_ : Belongs M x v),
    ∃ u : Fin n → WittVector p A,
      go (x.comp (algebraMap A B)) u = v ∧
      ∃ w, M.mulVec w = go (algebraMap A B) u

end OAI.NumberTheory.Langlands.LatticeModifications.Drop
