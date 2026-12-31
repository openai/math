module

public import OAI.NumberTheory.Langlands.LocalFieldIntegers
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupDefs

/-!
# Minuscule Hecke operators: indexing type

Over a nonarchimedean local field `K`, the Hecke cosets for the r-th minuscule
operator are indexed by residue subspaces of codimension `r`. We define this
indexing type, the associated lattices, and coset representatives (by choice;
correctness in separate file).
-/

@[expose] public section

noncomputable section

open scoped Matrix
open IsLocalRing

namespace OAI.NumberTheory.Langlands.Satake

/-- Indexing type for the r-th minuscule Hecke operator. -/
@[ext]
structure Cell (n : ℕ) (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (r : ℕ) where
  sub : Submodule (resField K) (Fin n → resField K)
  rk : Module.finrank (resField K) sub + r = n

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℕ}

instance [LocalFld K] : Finite (Cell n K r) :=
  Finite.of_injective Cell.sub fun _ _ h => Cell.ext h

instance [LocalFld K] : Fintype (Cell n K r) :=
  Fintype.ofFinite _

/-- Column lattice of an invertible matrix. -/
def colLattice (g : MGL n K) : Set (Fin n → K) :=
  Set.range fun v : Fin n → integers K => g.val *ᵥ fun i => (v i : K)

/-- Lattice defined by a residue subspace. -/
def Cell.lattice (W : Cell n K r) : Set (Fin n → K) :=
  (fun v : Fin n → integers K => fun i => (v i : K)) ''
    {v | (fun i => residue (integers K) (v i)) ∈ W.sub}

open Classical in
/-- A coset representative, chosen to have column lattice `W.lattice` if possible. -/
def Cell.rep (W : Cell n K r) : MGL n K :=
  if h : ∃ g, colLattice g = W.lattice then h.choose else 1

end OAI.NumberTheory.Langlands.Satake
