module

public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Jordan blocks

We index block lengths by m : ℕ, meaning length m+1. For an operator A
and eigenvalue x, `nullity A x n` is the dimension of the generalized
eigenspace for kernel exponent n. We use its second difference to define
the number of blocks of each length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Nullity of `(A - x)^n`. -/
def nullity (A : Module.End k V) (x : k) (n : ℕ) : ℕ :=
  Module.finrank k (A.genEigenspace x n)

/-- Number of Jordan blocks of size m + 1 for eigenvalue x. -/
def count (A : Module.End k V) (x : k) (m : ℕ) : ℕ :=
  nullity A x (m + 1) * 2 - nullity A x m - nullity A x (m + 2)

/-- A Jordan basis with blocks prescribed by eigenvalues `a` and lengths `m+1`. -/
structure JordanBasis (A : Module.End k V)
    {ι : Type*} (a : ι → k) (m : ι → ℕ) where
  basis : Module.Basis ((i : ι) × Fin (m i + 1)) k V
  step (i : ι) (j : Fin (m i)) :
    A (basis ⟨i, j.castSucc⟩) =
      a i • basis ⟨i, j.castSucc⟩ + basis ⟨i, j.succ⟩
  last (i : ι) : A (basis ⟨i, Fin.last _⟩) = a i • basis ⟨i, Fin.last _⟩

end OAI.NumberTheory.Langlands.Jordan
