module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import OAI.NumberTheory.Langlands.Satake.Cell
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.HilbRepCore

/-!
# Satake parameters via minuscule eigenvalues

Definition of the Satake multiset of a spherical class in the unitary dual
of a nonarchimedean local GL. Characterized by the minuscule eigenvalues
on fixed vectors. Total function; intended use on spherical representations
of positive rank. Normalization matches normalized induction (trivial
representation receives the powers from `q^((1-n)/2)` to `q^((n-1)/2)`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} {K : Type} [NontriviallyNormedField K]

/-- Existence of a nonzero vector fixed by the standard maximal compact. -/
def HilbDual.Spherical (π : HilbDual (MGL n K)) : Prop :=
  π.rep.fixed (MGL.maxK n K) ≠ ⊥

variable [IsUltrametricDist K]

/-- Target eigenvalue for the r-th minuscule Hecke operator. -/
def Satake.eigen (n : ℕ) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    (A : Multiset ℂ) (r : ℕ) : ℂ :=
  (Real.sqrt (resCard K) : ℂ) ^ (r * (n-r)) * A.esymm r

variable [LocalFld K]

open Satake

/-- The minuscule eigenrelations on fixed vectors. -/
structure HilbRep.HasSatake (π : HilbRep (MGL n K)) (A : Multiset ℂ) : Prop where
  card : A.card = n
  hecke (r : ℕ) (hr : r ≤ n) {v : π} (hv : v ∈ π.fixed (MGL.maxK n K)) :
    ∑ W : Cell n K r, π.ρ W.rep v = eigen n K A r • v

open Classical in
/-- Satake parameter of a spherical representation, via minuscule eigenvalues. -/
def HilbDual.satake (π : HilbDual (MGL n K)) : Multiset ℂ :=
  if h : ∃ A, π.rep.HasSatake A then h.choose else 0

/-- Minuscule eigenrelations on a function, with the right regular convention. -/
structure Satake.HasEigen (A : Multiset ℂ) (W : MGL n K → ℂ) : Prop where
  card : A.card = n
  right (g : MGL n K) {k : MGL n K} (hk : k ∈ MGL.maxK n K) : W (g * k) = W g
  hecke (r : ℕ) (hr : r ≤ n) (g : MGL n K) :
    ∑ C : Cell n K r, W (g * C.rep) = eigen n K A r * W g

end OAI.NumberTheory.Langlands
